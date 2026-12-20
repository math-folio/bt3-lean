module
public import LiftingProblem.BT3SepDivision

/-! # B. Local corners and their residue fields -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

variable (k) {R : Type u} [Ring R] [Algebra k R] [Module.Finite k R]
include k

def Connected (R : Type u) [Ring R] := ∀ e : R, e*e = e → e = 0 ∨ e = 1

theorem corner_nil (h : Connected R) (x : R) (n : ¬ IsUnit x) : IsNilpotent x := by
  let t := mulLeft k x
  have eq (m : ℕ) (y : R) : (t^m) y = x^m * y := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ m ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,mul_assoc]; rfl
  obtain ⟨m,d,pos⟩ := (t.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨a,ha,b,hb,s⟩ := Submodule.mem_sup.mp (show (1 : R) ∈ ker (t^m) ⊔ range (t^m)
    from d.sup_eq_top.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule k R)))
  have z : x^m*a = 0 := (eq m a).symm.trans (mem_ker.mp ha)
  obtain ⟨y,hy⟩ := hb
  rw [eq] at hy
  have ab : a*b = 0 := by
    apply Submodule.disjoint_def.mp d.disjoint
    · exact mem_ker.mpr (by rw [eq,← mul_assoc,z,zero_mul])
    · refine ⟨y - y*b,?_⟩
      rw [eq,mul_sub,← mul_assoc,hy,← one_sub_mul,show 1-b = a from (eq_sub_of_add_eq s).symm]
  have ib : b*b = b := by
    have e := congrArg (· * b) s
    rwa [add_mul,ab,zero_add,one_mul] at e
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  rcases h b ib with r | r
  · rw [r,add_zero] at s
    exact ⟨m,by rwa [s,mul_one] at z⟩
  · apply (n (isUnit_iff_exists_inv.mpr ⟨x^(m-1)*y,?_⟩)).elim
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel pos,hy,r]

theorem radical_of_nonunit (h : Connected R) {x : R} (n : ¬ IsUnit x) :
    x ∈ Ring.jacobson R := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  exact Block.radical_of_left_nil fun y ↦ corner_nil k h _ fun a ↦ n (isUnit_of_mul_isUnit_right a)

theorem residue_field [Nontrivial R] [IsSepClosed k] (h : Connected R) :
    IsField (R ⧸ Ring.jacobson R) := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have nt : Nontrivial (R ⧸ Ring.jacobson R) := by
    refine ⟨0,1,fun e ↦ ?_⟩
    have m : (1 : R) ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_one (Ideal.Quotient.mk _)).trans e.symm)
    obtain ⟨d,hd⟩ := IsArtinianRing.isNilpotent_jacobson R
    have t := Ideal.pow_mem_pow m d
    rw [one_pow,show Ring.jacobson R ^ d = ⊥ from hd] at t
    exact one_ne_zero (Ideal.mem_bot.mp t)
  have u (x : R ⧸ Ring.jacobson R) (n : x ≠ 0) : IsUnit x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (show IsUnit a from Classical.byContradiction fun bad ↦
      n (Ideal.Quotient.eq_zero_iff_mem.mpr (radical_of_nonunit k h bad))).map _
  have : IsDomain (R ⧸ Ring.jacobson R) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
      ⟨⟨fun {x _} e ↦ or_iff_not_imp_left.mpr fun n ↦ (u x n).mul_right_eq_zero.mp e⟩,nt⟩
  exact ⟨⟨0,1,zero_ne_one⟩,commutative k,fun n ↦ (u _ n).exists_right_inv⟩

end Subspace
end LiftingProblem.BT3.FinitePart
