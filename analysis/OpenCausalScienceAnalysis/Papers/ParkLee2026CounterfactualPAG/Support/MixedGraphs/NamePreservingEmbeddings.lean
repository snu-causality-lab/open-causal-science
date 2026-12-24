import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Set

/-! An injective assignment on named points extends to an injection of
the entire finite alphabet whenever the target has at least its size. -/

namespace CtfLean.NamePreservingEmbeddings

theorem exists_embedding_extending_names {Name Original Larger : Type*}
    [Fintype Name] [Fintype Original] [Fintype Larger]
    (source : Name ↪ Original) (target : Name ↪ Larger)
    (room : Fintype.card Original ≤ Fintype.card Larger) :
    ∃ embedding : Original ↪ Larger, ∀ name, embedding (source name) = target name := by
  classical
  let usedOriginal : Original → Prop := (· ∈ Set.range (source : Name → Original))
  let usedLarger : Larger → Prop := (· ∈ Set.range (target : Name → Larger))
  let _ : Fintype {v : Original // usedOriginal v} := Fintype.ofFinite _
  let _ : Fintype {v : Original // ¬ usedOriginal v} := Fintype.ofFinite _
  let _ : Fintype {v : Larger // usedLarger v} := Fintype.ofFinite _
  let _ : Fintype {v : Larger // ¬ usedLarger v} := Fintype.ofFinite _
  let srcSplit := Equiv.sumCompl usedOriginal
  let dstSplit := Equiv.sumCompl usedLarger
  let srcNames := Equiv.ofInjective (source : Name → Original) source.injective
  let dstNames := Equiv.ofInjective (target : Name → Larger) target.injective
  have srcParts := Fintype.card_congr srcSplit
  have dstParts := Fintype.card_congr dstSplit
  have srcCount : Fintype.card Name = Fintype.card {v : Original // usedOriginal v} :=
    Fintype.card_congr srcNames
  have dstCount : Fintype.card Name = Fintype.card {v : Larger // usedLarger v} :=
    Fintype.card_congr dstNames
  rw [Fintype.card_sum, ← srcCount] at srcParts
  rw [Fintype.card_sum, ← dstCount] at dstParts
  have enough : Fintype.card {v : Original // ¬ usedOriginal v} ≤
      Fintype.card {v : Larger // ¬ usedLarger v} := by omega
  let fresh : {v : Original // ¬ usedOriginal v} ↪ {v : Larger // ¬ usedLarger v} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le enough)
  let summed := (srcNames.symm.trans dstNames).toEmbedding.sumMap fresh
  refine ⟨srcSplit.symm.toEmbedding.trans (summed.trans dstSplit.toEmbedding), ?_⟩
  intro name
  have onName : srcSplit.symm (source name) = Sum.inl (srcNames name) := by
    apply srcSplit.injective
    rw [Equiv.apply_symm_apply]
    rfl
  change dstSplit (summed (srcSplit.symm (source name))) = target name
  rw [onName]
  change (dstNames (srcNames.symm (srcNames name))).val = target name
  rw [Equiv.symm_apply_apply]
  rfl

#print axioms exists_embedding_extending_names

end CtfLean.NamePreservingEmbeddings
