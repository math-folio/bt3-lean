module
public import LiftingProblem.BT3Level

/-! # B. The antichain bound for actual subquotients -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

namespace Direct
variable [IsSepClosed k] {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    {a : X ∈ C}

theorem actions_commute (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (F : Family W X) (r : corner B F) (s : Residue U) :
    Commute (cornerAction B F U r) (action ra a m F s) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact LinearMap.ext (fiber_commute (show Seen B F F r.val from r.property) p)

abbrev Position (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (F : Family W X) :=
  Level (cornerAction B F U) (action ra a m F)

def positionSection (s : Position ra a m F) : Section B F U s.part where
  l := headAct s.killed
  d := quotAct s.inv_d s.split
  commute := head_commute s.killed (quot_commute s.inv_l s.inv_d s.split
    (sub_commute s.top.1 s.top.2 (actions_commute ra a m F)))
  inc := s.inc
  proj := s.proj
  left := s.proj_left
  right p := s.proj_right (headMap k _ p)

def cost (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :=
  let l := finrank k (Head (corner B F))
  let d := finrank k (Residue U)
  max l d / min l d

theorem weight_arithmetic {l d w : ℕ} (p : 0 < w) (x : l ∣ w) (y : d ∣ w) (r : w = l ∨ w = d) :
    w/l * (w/d) = max l d / min l d := by
  rcases r with v | v
  · rw [max_eq_left ((Nat.le_of_dvd p y).trans v.le),min_eq_right ((Nat.le_of_dvd p y).trans v.le),
      v,Nat.div_self (p.trans_eq v),one_mul]
  · rw [max_eq_right ((Nat.le_of_dvd p x).trans v.le),min_eq_left ((Nat.le_of_dvd p x).trans v.le),
      v,Nat.div_self (p.trans_eq v),mul_one]

theorem position_weight [Infinite k] [Module.Finite k A] (t : Torsion C)
    (nf : FiberNF C W B U) (atF : AtomicOn B F) (s : Position ra a m F) :
    weight k (Head (corner B F)) (Residue U) s.part = cost B F U := by
  have lim : Limit (cornerAction B F U) (action ra a m F) := test_bound t ra a m nf atF
  have u := (lim.sub s.top.1 s.top.2).quot s.inv_l s.inv_d s.split
  have c := quot_commute s.inv_l s.inv_d s.split
    (sub_commute s.top.1 s.top.2 (actions_commute ra a m F))
  have p : 0 < finrank k s.part := finrank_pos_iff.mpr s.nontrivial
  have x := head_dvd (corner_field atF) s.killed
  have y := scalar_dvd (k := k) (V := s.part) (D := Residue U) (test_field m) (quotAct s.inv_d s.split)
  have r := Cost.small p x y (u _ (Test.single c s.killed))
  exact weight_arithmetic p x y r

def Misses {b : Y ∈ C} (s : Position ra a m F) (t : Position ra b m G) : Prop :=
  ∀ r : morphisms B G F, ∀ x ∈ t.hi, onFiber B G F U r x ∈ s.lo

variable {ι : Type} [Fintype ι] {M : ι → Obj k A} {H : ∀ i, Family W (M i)}
    {members : ∀ i, M i ∈ C}

theorem antichain [Infinite k] [Module.Finite k A] (t : Torsion C)
    (nf : FiberNF C W B U) (e : Distinct B H)
    (s : ∀ i, Position ra (members i) m (H i)) (h : ∀ i j, i ≠ j → Misses (s i) (s j)) :
    (∑ i, cost B (H i) U) < 4 := by
  classical
  have : ∀ i, Nontrivial (s i).part := fun i ↦ (s i).nontrivial
  have sep : Separate (fun i ↦ positionSection (s i)) :=
    fun i j n r x ↦ (s i).proj_zero (h i j n r _ x.val.property)
  have w := separate_weight _ t ra m nf members sep e
  exact (Finset.sum_congr rfl (fun i _ ↦ (position_weight t nf (e.atom i) (s i)).symm)).trans_lt w

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
