module
public import LiftingProblem.BT3AtomTypes

/-! # A1. Collect the terms into a finite matrix of integers -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

variable {I : Ideal A} {P Q : Ends k A}

namespace Ends

universe v
variable {ι : Type v} [Fintype ι] (p : ι → Ends k A)

def dotNat {M : Type*} [AddCommMonoid M] (v : ι → M) : (ι → ℕ) →+ M where
  toFun x := ∑ i, x i • v i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem dot_one [DecidableEq ι] {M : Type*} [AddCommMonoid M] (v : ι → M) (i : ι) :
    dotNat v (Pi.single i 1) = v i := by
  change ∑ j, (Pi.single i 1 : ι → ℕ) j • v j = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · exact fun j _ n ↦ by rw [Pi.single_eq_of_ne n,zero_smul]
  · simp

def matrix : (ι → ℕ) →+ (ι → ℕ) →+ ℤ :=
  dotNat (fun i ↦ dotNat (fun j ↦ (p i).pairing (p j)))

def mass := dotNat (fun i ↦ (p i).size)

def Represents (P : Ends k A) (x : ι → ℕ) : Prop :=
  P.size = mass p x ∧
  (∀ T, P.pairing T = dotNat (fun i ↦ (p i).pairing T) x) ∧
  (∀ T : Ends k A, T.pairing P = dotNat (fun i ↦ T.pairing (p i)) x)

variable {p} {x y : ι → ℕ}

theorem Represents.self_eq (h : Represents p P x) : P.pairing P = matrix p x x := by
  rw [h.2.1]
  simp only [dotNat,matrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (h.2.2 (p i))

theorem Represents.move (h : Represents p P x) (e : Q.Iso P) : Represents p Q x :=
  ⟨e.size_eq.trans h.1,fun _ ↦ (e.pairing_eq (Iso.refl _)).trans (h.2.1 _),
    fun _ ↦ ((Iso.refl _).pairing_eq e).trans (h.2.2 _)⟩

theorem Represents.single [DecidableEq ι] (i : ι) :
    Represents p (p i) (Pi.single i 1) :=
  ⟨(dot_one (fun i ↦ (p i).size) i).symm,fun T ↦ (dot_one (fun j ↦ (p j).pairing T) i).symm,
    fun T ↦ (dot_one (fun j ↦ T.pairing (p j)) i).symm⟩

variable [Module.Finite k A]
theorem Represents.sum (h : Represents p P x) (g : Represents p Q y) :
    Represents p (P.sum Q) (x+y) :=
  ⟨by rw [size_sum,h.1,g.1,map_add],fun T ↦ by rw [pairing_left,h.2.1,g.2.1,map_add],
    fun T ↦ by rw [pairing_right,h.2.2,g.2.2,map_add]⟩

theorem Represents.zero (h : P.size = 0) : Represents p P 0 := by
  have : Subsingleton P.X.V := Module.finrank_zero_iff.mp (Nat.add_eq_zero_iff.mp h).1
  have : Subsingleton P.Y.V := Module.finrank_zero_iff.mp (Nat.add_eq_zero_iff.mp h).2
  let _ := uniqueOfSubsingleton (0 : P.X.V)
  let _ := uniqueOfSubsingleton (0 : P.Y.V)
  have e (T : Ends k A) : (P.sum T).Iso T :=
    ⟨⟨LinearEquiv.uniqueProd⟩,⟨LinearEquiv.uniqueProd⟩⟩
  refine ⟨h.trans (map_zero _).symm,fun T ↦ ?_,fun T ↦ ?_⟩
  · have le := (e T).pairing_eq (Iso.refl T)
    rw [pairing_left] at le
    rw [map_zero]
    omega
  · have le := (Iso.refl T).pairing_eq (e T)
    rw [pairing_right] at le
    rw [map_zero]
    omega


theorem realize_vector (a : ∀ i, Atom I (p i)) (x : ι → ℕ) (n : x ≠ 0) :
    ∃ P, Feasible I P ∧ Represents p P x ∧ P.size ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  have l : (Pi.single i 1 : ι → ℕ) ≤ x := by
    intro j
    by_cases e : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact Nat.one_le_iff_ne_zero.mpr hi
    · rw [Pi.single_eq_of_ne e]
      exact Nat.zero_le _
  obtain ⟨y,hy⟩ := exists_add_of_le l
  have big : (p i).size ≠ 0 := by
    have b : 0 < (p i).X.dim := finrank_pos_iff.mpr (a i).2.1
    unfold size
    omega
  by_cases z : y = 0
  · rw [hy,z,add_zero]
    exact ⟨_,(a i).1,Represents.single i,big⟩
  · have lt : ∑ j, y j < ∑ j, x j := by
      rw [hy]
      simp [Finset.sum_add_distrib, Pi.single_apply]
    obtain ⟨P,h,r,t⟩ := realize_vector a y z
    rw [hy]
    exact ⟨_,(a i).1.sum h,(Represents.single i).sum r,by rw [size_sum]; omega⟩
termination_by ∑ j, x j

theorem matrix_positive (a : ∀ i, Atom I (p i)) (pos : Positive k I) :
    ∀ x, x ≠ 0 → 0 < matrix p x x := by
  intro x n
  obtain ⟨P,h,r,t⟩ := realize_vector a x n
  rw [← r.self_eq]
  exact h.positive pos t

def reps (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (i : Types k I) : Ends k A :=
  i.out.val

theorem vector_of_feasible [Fintype (Types k I)] [DecidableEq (Types k I)]
    (h : Feasible I P) [IsSemisimpleModule A P.Y.V] :
    ∃ x, Represents (reps k I) P x := by
  apply induction_feasible (C := fun R ↦ ∃ x, Represents (reps k I) R x) _ _ _ h
  · exact fun _ n ↦ ⟨_, Represents.zero n⟩
  · intro R a
    let i : Types k I := Quotient.mk _ ⟨R,a⟩
    have e : Iso (reps k I i) R := Quotient.exact (Quotient.out_eq i)
    exact ⟨_, (Represents.single i).move e.symm⟩
  · rintro R S T e ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_, (hx.sum hy).move e⟩

end Ends
end LiftingProblem.BT3.FinitePart
