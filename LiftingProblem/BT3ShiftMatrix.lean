module
public import LiftingProblem.BT3Shift

/-! # B1. Triangular coordinates and the matrix of the shift -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}
variable {T Z : Submodule k V} {i : Head R ≃ₐ[k] D}
variable {n : ℕ}
namespace Shift
variable (s : Shift l d i n)

def coords : V ≃ₗ[k] (Fin n → D) := (LinearEquiv.ofBijective _ s.basis).symm

theorem coords_combine (a : Fin n → D) : s.coords (combine d s.v n a) = a :=
  s.coords.apply_symm_apply a

theorem expand (x : V) : ∑ j : Fin n, d (s.coords x j) (s.v j) = x :=
  s.coords.symm_apply_apply x

theorem coeff (t : D) (j : Fin n) : s.coords (d t (s.v j)) = Pi.single j t :=
  (congrArg s.coords (combine_single d s.v j t).symm).trans (s.coords_combine _)

theorem coords_v (j : Fin n) : s.coords (s.v j) = Pi.single j 1 := by
  have e := s.coeff 1 j
  rw [map_one] at e
  exact e

theorem coords_smul (t : D) (x : V) (j : Fin n) :
    s.coords (d t x) j = t * s.coords x j := by
  let a := s.coords x
  have e : d t x = combine d s.v n (fun j ↦ t * a j) := by
    refine (congrArg (d t) (s.expand x).symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (map_mul d t (a i)).symm (s.v i)
  rw [e,s.coords_combine]

def matrixLin : R →ₗ[k] Square D n where
  toFun a := Matrix.of fun z j ↦ s.coords (l a (s.v j)) z
  map_add' a b := Matrix.ext fun z j ↦ by
    change s.coords (l (a+b) (s.v j)) z = s.coords (l a (s.v j)) z + s.coords (l b (s.v j)) z
    rw [map_add,LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' t a := Matrix.ext fun z j ↦ by
    change s.coords (l (t • a) (s.v j)) z = t • s.coords (l a (s.v j)) z
    rw [map_smul,LinearMap.smul_apply,map_smul,Pi.smul_apply]

variable (g : IsField D) (c : ∀ r t, Commute (l r) (d t))

include g c in
theorem act (r : R) (x : V) (z : Fin n) :
    s.coords (l r x) z = ∑ j, s.matrixLin r z j * s.coords x j := by
  have e := congrArg (fun y ↦ s.coords (l r y) z) (s.expand x).symm
  refine e.trans ?_
  simp only [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show l r (d (s.coords x j) (s.v j)) = d (s.coords x j) (l r (s.v j)) from
    DFunLike.congr_fun (c _ _).eq _,s.coords_smul,g.mul_comm]
  rfl

def matrix (g : IsField D) (c : ∀ r t, Commute (l r) (d t)) : R →ₐ[k] Square D n :=
  AlgHom.ofLinearMap s.matrixLin
    (Matrix.ext fun z j ↦ by
      change s.coords (l 1 (s.v j)) z = (1 : Square D n) z j
      rw [map_one,one_apply_eq_self,s.coords_v,Pi.single_apply,Matrix.one_apply])
    (fun a b ↦ Matrix.ext fun z j ↦ by
      change s.coords (l (a*b) (s.v j)) z = _
      rw [map_mul,Matrix.mul_apply]
      exact s.act g c a (l b (s.v j)) z)

theorem shift_entry (z j : Fin n) :
    s.matrix g c s.r z j = if z.val = j.val + 1 then 1 else 0 := by
  change s.coords (l s.r (s.v j)) z = _
  rw [s.advance]
  by_cases e : j.val+1 < n
  · have h := congrFun (s.coords_v ⟨j.val+1,e⟩) z
    simp only [Pi.single_apply,Fin.ext_iff] at h
    exact h
  · have u : j.val+1 = n := by omega
    rw [u,s.last,map_zero,ite_eq_right (by omega)]
    rfl

variable [Module.Finite k D] [Module.Finite k V]

include g in
theorem below {j : ℕ} (b : j ≤ n) (x : V) (m : x ∈ s.flag.atN j) (z : Fin n)
    (u : z.val < j) : s.coords x z = 0 :=
  let ⟨a,e,h⟩ := s.flag.span g s.v s.level j b x m
  (congrFun ((congrArg s.coords e.symm).trans (s.coords_combine a)) z).trans (h z u)

theorem triangular (r : R) (z j : Fin n) (h : z ≤ j) :
    s.matrix g c r z j = if z = j then i (headMap k _ r) else 0 := by
  let a := i (headMap k _ r)
  have u := (s.flag.step j j.isLt).2.2.2 r _ (s.level j j.isLt).1
  have t := s.below g j.isLt _ u z (Nat.lt_succ_of_le h)
  rw [map_sub,Pi.sub_apply,sub_eq_zero,s.coeff,Pi.single_apply] at t
  exact t

end Shift
end Subspace
end LiftingProblem.BT3.FinitePart
