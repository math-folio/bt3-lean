module

public import LiftingProblem.BT3ScalarLift
public import LiftingProblem.BT3Elimination

/-! # The two finite systems for arbitrary A in BT3, I2

Use k[y] for maps with image in the constant part, and k(x)[y]
for all maps. In both systems y acts by precomposition. -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix LinearMap

universe u
variable {R k S n J : Type u} [CommRing R] [Field k] [Field S] [Fintype n] [DecidableEq n]

def select (P : n → n → Prop) : Matrix (n × n) (n × n) R :=
  letI := Classical.propDecidable
  Matrix.of fun i j ↦ if P i.1 i.2 then if j = i then 1 else 0 else 0

theorem select_apply {N : Type u} [AddCommGroup N] [Module R N]
    (P : n → n → Prop) (v : n × n → N) (i : n × n) [Decidable (P i.1 i.2)] :
    rows (select P : Matrix _ _ R) v i = if P i.1 i.2 then v i else 0 := by
  classical
  by_cases h : P i.1 i.2 <;> simp [rows,select,h,ite_smul]

def system (s : k[X]) (B : J → n → n → k[X]) (W : J → n → n → S)
    [Algebra k S] (Z : n → n → Prop) :
    Matrix ((J × n × n) ⊕ (n × n)) (n × n) S[X] :=
  Matrix.of fun a l ↦ match a with
  | .inl (r,i,j) =>
    (if l.1 = i then (B r l.2 j).map (algebraMap k S) else 0) -
    (if l.2 = j then Polynomial.C (W r i l.1) * s.map (algebraMap k S) else 0)
  | .inr ij => select Z ij l

variable [Algebra k S]

theorem system_apply {N : Type u} [AddCommGroup N] [Module S[X] N]
    (s : k[X]) (B : J → n → n → k[X]) (W : J → n → n → S)
    (Z : n → n → Prop) (v : n × n → N)
    (hz : ∀ i j, Z i j → v (i,j) = 0)
    (he : ∀ r i j, (∑ l, (B r l j).map (algebraMap k S) • v (i,l)) =
      ∑ l, (Polynomial.C (W r i l) * s.map (algebraMap k S)) • v (l,j)) :
    rows (system s B W Z) v = 0 :=
  _root_.funext fun a ↦ match a with
  | .inr ij =>
    letI := Classical.propDecidable
    (select_apply (R := S[X]) Z v ij).trans (ite_eq_right_iff.mpr (hz _ _))
  | .inl (r,i,j) => by
    simp only [rows,system,Matrix.of_apply,sub_smul,Finset.sum_sub_distrib,ite_smul,
      zero_smul,Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_eq_zero] using he r i j

variable [Fintype J]

/-- A finite kernel inclusion over S(y), independent of the infinite modules. -/
def Implication (s : k[X]) (B : J → n → n → k[X]) (W : J → n → n → S)
    (Z P : n → n → Prop) : Prop :=
  let φ := algebraMap S[X] (RatFunc S)
  (toLin' ((system s B W Z).map φ)).ker ≤
    (toLin' ((select P : Matrix _ _ S[X]).map φ)).ker

theorem Implication.uniform {s : k[X]} {B : J → n → n → k[X]} {W : J → n → n → S}
    {Z P : n → n → Prop} (h : Implication s B W Z P) :
    ∃ p : S[X], p ≠ 0 ∧
      ∀ (N : Type u) [AddCommGroup N] [Module S[X] N] (v : n × n → N),
        (∀ i j, Z i j → v (i,j) = 0) →
        (∀ r i j, (∑ l, (B r l j).map (algebraMap k S) • v (i,l)) =
          ∑ l, (Polynomial.C (W r i l) * s.map (algebraMap k S)) • v (l,j)) →
        ∀ i j, P i j → p • v (i,j) = 0 :=
  let ⟨p,hp,kill⟩ := universal_annihilator.{u} (RatFunc S) (system s B W Z)
    (select P) h
  ⟨p,hp,fun N _ _ v hz he i j e ↦
    have eq := kill N v (system_apply s B W Z v hz he) (i,j)
    letI : Decidable (P i j) := isTrue e
    by rwa [select_apply, ite_eq_left e] at eq⟩

end LiftingProblem.BT3.Block
