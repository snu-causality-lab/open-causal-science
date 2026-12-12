import Lean.Data.Json
import OpenCausalScience.Papers.DaSilvaEtAl2026.ExpertFeedback

/-! Exact posterior and elicitation inputs for the fixed-confidence model
in da Silva et al. (2026), Equation (4) and Algorithm 2. -/

open Lean (Json toJson)
open OpenCausalScience.Papers.DaSilvaEtAl2026.ExpertFeedback

private def massText (value : Rat) : String :=
  s!"{value.num}/{value.den}"

private def row (mass : Relation → Rat) : Json :=
  toJson (labels.map fun label => massText (mass label))

private def fixture : Json :=
  Json.mkObj [
    ("labels", toJson (["none", "forward", "reverse", "bidirected"] : List String)),
    ("conflicting_feedback", Json.mkObj [
      ("accuracy", toJson (massText (3 / 4))),
      ("prior", row uniformPrior),
      ("reports", toJson (["forward", "forward", "reverse"] : List String)),
      ("posterior", row (posterior uniformPrior (3 / 4) exampleHistory))
    ]),
    ("four_graph_weights", Json.mkObj [
      ("accuracy", toJson (massText (7 / 10))),
      ("prior", row fourGraphPrior),
      ("reports", toJson (["forward"] : List String)),
      ("posterior", row (posterior fourGraphPrior (7 / 10) [.forward]))
    ]),
    ("no_edge_feedback", Json.mkObj [
      ("accuracy", toJson (massText (7 / 10))),
      ("prior", row noEdgeFirstPrior),
      ("reports", toJson (["none"] : List String)),
      ("posterior", row (posterior noEdgeFirstPrior (7 / 10) [.none]))
    ]),
    ("active_query", Json.mkObj [
      ("accuracy", toJson (massText (7 / 10))),
      ("prior", row twoGraphPrior),
      ("reports", toJson (["forward"] : List String)),
      ("answer_weights", row (priorPredictive twoGraphPrior (7 / 10))),
      ("posterior_by_answer", .arr ((labels.map fun answer =>
        row (posterior twoGraphPrior (7 / 10) [answer, .forward])).toArray))
    ])
  ]

#eval IO.println fixture.compress
