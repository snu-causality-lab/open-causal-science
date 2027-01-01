#!/usr/bin/env python3
"""List Markdown reviews that need attention. Never assign a verdict or fetch a URL."""

import argparse
import csv
import hashlib
import re
import shlex
import subprocess
from datetime import date
from functools import lru_cache
from pathlib import Path

COLUMNS = ("document sha256 reviewed model effort runner revision edition verdict scope finding "
           "sources inputs inputs_sha256").split()


@lru_cache(maxsize=None)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def local(root, name):
    p = (root / name).resolve()
    if root not in p.parents or Path(name).is_absolute():
        raise ValueError(f"Expected a repository-relative path: {name}")
    return p


def inputs_digest(root, names):
    # Include the names. Renaming a file can also break an example.
    hashes = hashlib.sha256()
    for name in sorted(set(names)):
        hashes.update(f"{digest(local(root, name))}  {name}\n".encode())
    return hashes.hexdigest()


def reviews(root):
    with (root / "docs/fact-checks.tsv").open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != COLUMNS:
            raise ValueError("Unexpected review columns")
        rows = {}
        for row in reader:
            if None in row or not all(row.values()):
                raise ValueError(f"Missing or extra field on line {reader.line_num}")
            name = row["document"]
            date.fromisoformat(row["reviewed"])
            if name in rows or row["verdict"] not in {"checked", "corrected", "open"}:
                raise ValueError(f"Duplicate document or unknown verdict: {name}")
            for field in ("sha256", "inputs_sha256"):
                if not re.fullmatch("[0-9a-f]{64}", row[field]):
                    raise ValueError(f"Invalid {field}: {name}")
            if not re.fullmatch("[0-9a-f]{40}(?:[0-9a-f]{24})?", row["revision"]):
                raise ValueError(f"Invalid revision: {name}")
            for source in row["sources"].split():
                if source != "-" and not re.fullmatch(
                    r"https?://[^#\s]+(?:#sha256=[0-9a-f]{64})?", source
                ):
                    raise ValueError(f"Invalid source: {name}")
            rows[name] = row
    return rows


def inputs(row):
    return [] if row["inputs"] == "-" else shlex.split(row["inputs"])


def show_review(row):
    print(row["document"], row["verdict"], row["reviewed"])
    print("Reviewer", row["model"], row["effort"], row["runner"])
    print("Base revision", row["revision"])
    print("Reviewed SHA-256", row["sha256"])
    print("Edition", row["edition"])
    print("Scope", row["scope"])
    print("Finding", row["finding"])
    for source in row["sources"].split():
        if source != "-":
            print("Source", source)
    for name in inputs(row):
        print("Input", name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--model", help="require this exact reviewer ID")
    parser.add_argument("--source", nargs=2, action="append", default=[],
                        metavar=("URL", "FILE"), help="compare a supplied edition locally")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="DOCUMENT",
                      help="show the recorded evidence and status of just this document")
    mode.add_argument("--fingerprint", metavar="DOCUMENT",
                      help="print document and input digests after a manual review")
    parser.add_argument("--input", action="append", help="override the input list for --fingerprint")
    args = parser.parse_args()
    try:
        return check(args)
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


def check(args):
    root = args.repo.resolve()
    rows = reviews(root)
    if args.fingerprint:
        if args.source or args.model:
            raise ValueError("--fingerprint cannot check sources or reviewer IDs")
        name = args.fingerprint
        deps = args.input if args.input is not None else inputs(rows.get(name, {"inputs": "-"}))
        print(digest(local(root, name)), inputs_digest(root, deps), sep="\t")
        return 0
    if args.input:
        raise ValueError("--input requires --fingerprint")

    files = subprocess.check_output([
        "git", "-C", str(root), "ls-files", "-z", "--cached", "--others",
        "--exclude-standard", "--", ":(icase)*.md",
    ]).decode().split("\0")
    current = {p for p in files if p and local(root, p).is_file()}
    supplied = [(url, digest(Path(file))) for url, file in args.source]
    matched = set()
    reusable = pending = changed = 0
    names = current | rows.keys()
    if args.show is not None:
        if args.show not in names:
            raise ValueError(f"Unknown document: {args.show}")
        names = {args.show}
        if args.show in rows:
            show_review(rows[args.show])
    for name in sorted(names):
        if name not in current or name not in rows:
            print("removed" if name in rows else "new", name)
            changed += 1
            continue
        row = rows[name]
        reasons = []
        if digest(local(root, name)) != row["sha256"]:
            reasons.append("changed")
        try:
            if inputs_digest(root, inputs(row)) != row["inputs_sha256"]:
                reasons.append("inputs")
        except FileNotFoundError:
            reasons.append("inputs")
        if args.model and row["model"] != args.model:
            reasons.append("model")
        editions = {}
        for source in row["sources"].split():
            url, _, expected = source.partition("#sha256=")
            editions.setdefault(url, set()).add(expected)
        for url, supplied_hash in supplied:
            if url in editions:
                matched.add(url)
                if supplied_hash not in editions[url]:
                    reasons.append("edition")
        if reasons:
            print(",".join(dict.fromkeys(reasons)), name)
            changed += 1
        if row["verdict"] == "open":
            if args.show is None:
                print("open", name, row["finding"])
            pending += 1
        elif not reasons:
            reusable += 1
    for url in sorted({url for url, _ in supplied} - matched):
        print("unrecorded source", url)
        changed += 1
    print(f"{reusable} reusable, {pending} open, {changed} changes")
    return int(bool(changed))


if __name__ == "__main__":
    raise SystemExit(main())
