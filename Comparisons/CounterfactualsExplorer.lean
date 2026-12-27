module

public import Comparisons.Counterfactuals
public import Linglib.Semantics.Conditionals.Closest
public import Lean.Data.Json

/-!
# The data of the page on counterfactuals

Everything that the page of `scripts/gen_counterfactuals_page.py` shows about similarity is computed
here from `Comparisons/Counterfactuals.lean`: the table `Follows` for every choice of assumptions, and,
for every way of ranking four worlds, the assumptions it satisfies and the closest worlds of every
proposition. Who holds which assumption is read by the script from `standing/conditionals.toml`.

The page splits an inference into the statements of its premises and conclusion (`Inference.parts`), to
say which of them are true in a drawing. The counterexamples it offers are those of
`counterexamples_fail`.
-/

@[expose] public section

namespace Counterfactuals

open Lean (Json toJson)

/-- The declaration that states the assumption in the library. -/
def Assumption.decl : Assumption → Lean.Name
  | weakCentering => ``Conditional.IsWeaklyCentered
  | centering => ``Conditional.IsCentered
  | limit => ``Conditional.LimitAssumption
  | uniqueness => ``Conditional.StalnakerAssumption

/-- The assumption's name. -/
def Assumption.label : Assumption → String
  | weakCentering => "Weak centering"
  | centering => "Centering"
  | limit => "The Limit Assumption"
  | uniqueness => "Uniqueness"

/-- The assumptions, in order. -/
def assumptions : List Assumption := [.weakCentering, .centering, .limit, .uniqueness]

/-- The inferences, in order. -/
def inferences : List Inference :=
  [.modusPonens, .conjunctiveSufficiency, .excludedMiddle, .mightWould, .infinitary, .strengthening,
    .transitivity, .contraposition, .conjunction, .cases, .cautious, .rational]

/-- A statement about a drawing: an operator, and propositions written with `A`, `B`, `C`, `¬`, `∧` and
`∨`. -/
abbrev Statement := String × List String

/-- The premises and the conclusion of an inference. The operators are `would`, `might`, `true`, for truth
at the actual world, `possible`, and `either`, for *if A, C, or if A, not C*. -/
def Inference.parts : Inference → List Statement × Statement
  | modusPonens => ([("would", ["A", "C"]), ("true", ["A"])], ("true", ["C"]))
  | conjunctiveSufficiency => ([("true", ["A"]), ("true", ["C"])], ("would", ["A", "C"]))
  | excludedMiddle => ([], ("either", ["A", "C"]))
  | mightWould => ([("possible", ["A"]), ("might", ["A", "C"])], ("would", ["A", "C"]))
  | infinitary => ([], ("would", ["A", "C"]))
  | strengthening => ([("would", ["A", "C"])], ("would", ["A ∧ B", "C"]))
  | transitivity => ([("would", ["A", "B"]), ("would", ["B", "C"])], ("would", ["A", "C"]))
  | contraposition => ([("would", ["A", "C"])], ("would", ["¬C", "¬A"]))
  | conjunction => ([("would", ["A", "B"]), ("would", ["A", "C"])], ("would", ["A", "B ∧ C"]))
  | cases => ([("would", ["A", "C"]), ("would", ["B", "C"])], ("would", ["A ∨ B", "C"]))
  | cautious => ([("would", ["A", "B"]), ("would", ["A", "C"])], ("would", ["A ∧ B", "C"]))
  | rational => ([("would", ["A", "C"]), ("might", ["A", "B"])], ("would", ["A ∧ B", "C"]))

/-- The name of an inference, and an example from the literature with its source, or none. -/
def Inference.about : Inference → String × String × String
  | modusPonens => ("Modus ponens", "", "")
  | conjunctiveSufficiency => ("Conjunctive sufficiency", "", "")
  | excludedMiddle => ("Conditional excluded middle",
      "If Bizet and Verdi had been compatriots, they would have been Italian; or if they had been compatriots, they would not have been Italian.",
      "lewis-1973b")
  | mightWould => ("Might amounts to would",
      "Speaks against it: If I had gone out I might have gone shopping, but it is not true that I would have.",
      "")
  | infinitary => ("Conjoining infinitely many consequents",
      "If this line were over an inch long, it would be under 1 + 1/n inches, for each n. No length is all of these.",
      "lewis-1973b")
  | strengthening => ("Strengthening the antecedent",
      "Speaks against it: If Otto had come, it would have been lively; but if Otto and Anna had come, it would have been dreary.",
      "lewis-1973b")
  | transitivity => ("Transitivity",
      "Speaks against it: If Hoover had been born a Russian he would be a communist, and if he were a communist he would be a traitor; but not: if he had been born a Russian he would be a traitor.",
      "stalnaker-1968")
  | contraposition => ("Contraposition",
      "Speaks against it: If the bombing were halted, North Vietnam would not negotiate; but not: if it negotiated, the bombing would not have been halted.",
      "stalnaker-1968")
  | conjunction => ("Conjoined consequents", "", "")
  | cases => ("Reasoning by cases", "", "")
  | cautious => ("Cautious strengthening", "", "")
  | rational => ("Rational strengthening", "", "")

/-- The assumptions in a bit mask. -/
def chosen (mask : ℕ) : Finset Assumption :=
  ((assumptions.zipIdx.filter fun (_, i) ↦ mask.testBit i).map Prod.fst).toFinset

/-- The ranks of the four worlds, read from the digits of a number in base four. -/
def rankOf (n : ℕ) (v : Fin 4) : ℕ := n / 4 ^ v.val % 4

/-- The bit mask of a set of worlds. -/
def maskOf (a : Finset (Fin 4)) : ℕ := ∑ v ∈ a, 2 ^ v.val

/-- The set of worlds in a bit mask. -/
def worldsOf (mask : ℕ) : Finset (Fin 4) := Finset.univ.filter fun v ↦ mask.testBit v.val

theorem worldsOf_maskOf : ∀ a, worldsOf (maskOf a) = a := by decide

/-- Everything that the page shows, but for the standing of the assumptions. -/
def json : Json :=
  let statement (s : Statement) : Json := toJson (s.1 :: s.2)
  .mkObj [("assumptions", .arr (assumptions.map fun a ↦
      Json.mkObj [("name", .str a.label), ("decl", .str a.decl.toString)]).toArray),
    ("inferences", .arr (inferences.map fun P ↦
      Json.mkObj [("name", .str P.about.1), ("example", .str P.about.2.1), ("key", .str P.about.2.2),
        ("premises", .arr (P.parts.1.map statement).toArray),
        ("conclusion", statement P.parts.2)]).toArray),
    ("follows", toJson ((List.range 16).map fun m ↦
      inferences.map fun P ↦ decide (Follows (chosen m) P))),
    ("satisfies", toJson ((List.range 256).map fun n ↦
      assumptions.map fun a ↦ decide (a.HoldsAt (rankOf n)))),
    ("closest", toJson ((List.range 256).map fun n ↦
      (List.range 16).map fun a ↦ maskOf (closest (rankOf n) (worldsOf a)))),
    ("counterexamples", .arr (counterexamples.map fun e ↦
      Json.mkObj [("inference", toJson (inferences.findIdx (· = e.inference))),
        ("rank", toJson ((List.finRange 4).map e.rank)),
        ("props", toJson [maskOf e.props.1, maskOf e.props.2.1, maskOf e.props.2.2])]).toArray),
    ("proof", .str (``follows_iff).toString), ("closestProof", .str (``mem_would_iff_closest).toString),
    ("centeringProof", .str (``isCentered_of_uniqueness).toString),
    ("totalityProof", .str (``Conditional.exists_not_isRational_closestImp).toString)]

end Counterfactuals
