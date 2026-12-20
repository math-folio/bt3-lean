import LiftingProblem

/-! Axioms of the declarations listed in the appendix "Scope of verification".
Building this file prints them. Besides `propext`, `Classical.choice` and
`Quot.sound`, the only axioms should be `Literature.*`, and no `sorryAx`. -/

open LiftingProblem.BT3
#print axioms general_perfect
#print axioms general_charZero
#print axioms general_finite
#print axioms of_layer
#print axioms general_of_sepClosed_layers
#print axioms general_of_imperfect_layers
#print axioms general_of_walk
#print axioms parameterStep
#print axioms closed_layer
#print axioms Split.maximum
#print axioms Double.maximum_of_quotient
#print axioms Descent.infinite
