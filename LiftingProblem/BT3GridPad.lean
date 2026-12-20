module
public import LiftingProblem.BT3GridThree

/-! # B1. Embedding a rectangular box into three rows and columns -/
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
open LiftingProblem.BT3.FinitePart.Subspace.Triangle
variable {D : Type u} [Field D] [Algebra k D]
    {L R : Subalgebra k (Square D 3)} {S T : Submodule k (Square D 3)}

namespace Grid

variable {n p : ℕ} {M : Submodule k (Matrix (Fin p) (Fin n) D)}

def step (D : Type u) [Field D] (n : ℕ) : Square D n :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

theorem step_three : step D 3 = down D := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def pad (k : Type u) [Field k] [Algebra k D] :
    Matrix (Fin p) (Fin n) D →ₗ[k] Square D 3 where
  toFun x := Matrix.of fun i j ↦ if h : 3 ≤ i.val+p ∧ j.val < n then
    x ⟨i.val+p-3,by omega⟩ ⟨j.val,h.2⟩ else 0
  map_add' x y := by ext i j; simp only [Matrix.of_apply,Matrix.add_apply]; split <;> simp
  map_smul' a x := by ext i j; simp only [Matrix.of_apply,Matrix.smul_apply]; split <;> simp

theorem left_apply (x : Matrix (Fin p) (Fin n) D) (i : Fin p) (j : Fin n) :
    (step D p * x) i j = if h : 0 < i.val then x ⟨i.val-1,by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split
  · rw [Finset.sum_eq_single (⟨i.val-1,by omega⟩ : Fin p)]
    · simp [step,show i.val-1+1 = i.val by omega]
    · intro b _ ne
      simp only [ne_eq,Fin.ext_iff] at ne
      simp [step,show i.val ≠ b.val+1 by omega]
    · simp
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [step,show i.val ≠ b.val+1 by omega]

theorem right_apply (x : Matrix (Fin p) (Fin n) D) (i : Fin p) (j : Fin n) :
    (x * step D n) i j = if h : j.val+1 < n then x i ⟨j.val+1,h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split
  · rw [Finset.sum_eq_single (⟨j.val+1,by omega⟩ : Fin n)]
    · simp [step]
    · intro b _ ne
      simp only [ne_eq,Fin.ext_iff] at ne
      simp [step,show b.val ≠ j.val+1 by omega]
    · simp
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [step,show b.val ≠ j.val+1 by omega]

variable (x : Matrix (Fin p) (Fin n) D)

theorem pad_left (hp : p ≤ 3) : pad k (step D p * x) = down D * pad k x := by
  rw [← step_three]
  ext i j
  rw [left_apply]
  simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,left_apply]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

theorem pad_right (hn : n ≤ 3) : pad k (x * step D n) = pad k x * down D := by
  rw [← step_three]
  ext i j
  rw [right_apply]
  simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,right_apply]
  split_ifs <;> first | rfl | omega


def row (hp : p ≤ 3) (i : Fin p) : Fin 3 := ⟨3-p+i.val,by omega⟩
def col (hn : n ≤ 3) (j : Fin n) : Fin 3 := ⟨j.val,by omega⟩

theorem inside (hp : p ≤ 3) (hn : n ≤ 3) (i : Fin p) (j : Fin n) :
    pad k x (row hp i) (col hn j) = x i j := by
  simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,row,col]
  split
  · congr 2; omega
  omega

theorem recover (hp : p ≤ 3) (hn : n ≤ 3) (i : Fin p) (j : Fin n)
    (a : Free (M.map (pad k)) (row hp i) (col hn j)) : Free M i j := by
  intro v
  obtain ⟨y,h,e⟩ := a v
  suffices Matrix.single i j v = y by rwa [this]
  ext r s
  rw [← inside (k := k) y hp hn r s,e]
  simp only [Matrix.single_apply,Fin.ext_iff,row,col]
  split_ifs <;> first | rfl | omega

theorem padded_closed (hp : p ≤ 3) (hn : n ≤ 3) (h : Scaling M)
    (l : ∀ y ∈ M, step D p * y ∈ M) (r : ∀ y ∈ M, y * step D n ∈ M) :
    Closed (M.map (pad k)) := by
  constructor
  · rintro _ ⟨y,a,rfl⟩ t
    refine ⟨_,h y a t,?_⟩
    ext i j
    simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.smul_apply]
    split <;> simp
  · rintro _ ⟨y,a,rfl⟩
    exact ⟨_,l y a,pad_left y hp⟩
  · rintro _ ⟨y,a,rfl⟩
    exact ⟨_,r y a,pad_right y hn⟩

theorem small (s : p < 3 ∨ n < 3) : Exceptional (M.map (pad k)) := by
  have e (y) (m : y ∈ M.map (pad k)) : (∀ j, y 0 j = 0) ∨ (∀ i, y i 2 = 0) := by
    obtain ⟨z,_,rfl⟩ := m
    rcases s with a|a
    · left; intro j
      simp [pad,show ¬ 3 ≤ p by omega]
    right; intro i
    simp [pad,show ¬ 2 < n by omega]
  refine ⟨fun y m z ↦ ((e _ m).elim (fun h ↦ z (h _)) (fun h ↦ z (h _))).elim,
    fun y m a b ↦ ((e _ m).elim (fun h ↦ a (h _)) (fun h ↦ b (h _))).elim,?_⟩
  rintro _ ⟨y,m,f⟩
  exact ((e _ m).elim (fun h ↦ f 0 (h _)) (fun h ↦ f 2 (h _))).elim

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
