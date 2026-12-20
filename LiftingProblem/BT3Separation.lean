module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Adjoin.Basic

/-! # A vanishing test for the marked localizations in BT3 §22.3

B may have nilpotents. No separability or trace assumption is required.
For the application take K = k(x), B = K[y]/P, D = Dᵢ, S = D[y] inside B,
p = pᵢ(y), q its inverse. A basis is given by the initial powers of y.
-/

@[expose] public section
namespace LiftingProblem.BT3

open Submodule

private theorem dependent_step {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] (v : ℕ → M) :
    ∃ n, v (n+1) ∈ span R (v '' Set.Iic n) :=
  let F : ℕ →o Submodule R M :=
    ⟨fun n ↦ span R (v '' Set.Iic n), fun _ _ h ↦
      span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))⟩
  (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R M) F).elim
    fun n hn ↦ ⟨n, show v (n+1) ∈ F n from (hn (n+1) (Nat.le_succ n)).symm ▸
      (show v (n+1) ∈ F (n+1) from subset_span (Set.mem_image_of_mem v Set.self_mem_Iic))⟩

variable {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Finite ι]

/-- If no element of 1 - p S vanishes on any component, the only functional
bounded on the inverse powers (tested on a basis) is zero. -/
theorem separation_vanishing (D : Subring K) [IsNoetherianRing D]
    (S : Subalgebra D B) (b : Module.Basis ι K B)
    (p q : B) (hp : p ∈ S) (hpq : p * q = 1)
    (hu : ∀ r ∈ S, IsUnit (1 - p * r))
    (f : B →ₗ[K] K) (hb : ∀ (n : ℕ) i, f (q ^ n * b i) ∈ D) :
    f = 0 :=
  let v : ℕ → ι → D := fun n i ↦ ⟨_, hb n i⟩
  (dependent_step (R := D) v).elim fun n hn ↦
    have rep : ∀ w ∈ span D (v '' Set.Iic n), ∃ r ∈ S, ∀ i,
        ((w i : D) : K) = f (q ^ n * r * b i) := fun w hw ↦
      span_induction (R := D) (s := v '' Set.Iic n) (p := fun w _ ↦ ∃ r ∈ S, ∀ i, ((w i : D) : K) = f (q ^ n * r * b i))
        (fun _ hx ↦ hx.elim fun m hm ↦ hm.2 ▸
          have he : q ^ n * p ^ (n - m) = q ^ m := by
            rw [← pow_sub_mul_pow q (show m ≤ n from hm.1), mul_right_comm,
              ← mul_pow, mul_comm q, hpq, one_pow, one_mul]
          ⟨_, S.pow_mem hp (n-m), fun i ↦ (congrArg (fun a ↦ f (a * b i)) he).symm⟩)
        ⟨0, S.zero_mem, fun i ↦ by simp⟩
        (fun x y _ _ hx hy ↦ hx.elim fun a ha ↦ hy.elim fun c hc ↦
          ⟨_, S.add_mem ha.1 hc.1, fun i ↦ by
            simp only [Pi.add_apply, Subring.coe_add, ha.2, hc.2, mul_add, add_mul, map_add]⟩)
        (fun a x _ hx ↦ hx.elim fun r hr ↦
          ⟨_, S.smul_mem hr.1 a, fun i ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Subring.coe_mul, hr.2, Subring.smul_def,
              mul_smul_comm, smul_mul_assoc, map_smul]⟩) hw
    (rep _ hn).elim fun r hr ↦
      have he : f.comp (LinearMap.mulLeft K (q ^ (n+1))) =
          f.comp (LinearMap.mulLeft K (q ^ n * r)) := b.ext hr.2
      have hz : ∀ z, f ((1 - p * r) * z) = 0 := fun z ↦
        have eq : ∀ a : ℕ, q ^ a * p ^ a = 1 := fun a ↦
          (mul_pow q p a).symm.trans (by rw [mul_comm, hpq, one_pow])
        have h : f (q ^ (n+1) * (p ^ (n+1) * z)) = f (q ^ n * r * (p ^ (n+1) * z)) :=
          LinearMap.congr_fun he _
        by
          simpa only [sub_mul, one_mul, map_sub, sub_eq_zero, ← mul_assoc,
            eq, mul_right_comm (q ^ n) r (p ^ (n+1)),
            show q ^ n * p ^ (n+1) = p from by rw [pow_succ, ← mul_assoc, eq, one_mul]] using h
      (hu r hr.1).exists_right_inv.elim fun u hu' ↦
        LinearMap.ext fun z ↦ (show f z = 0 from by simpa only [← mul_assoc, hu', one_mul] using hz (u*z))

/-- The point condition in (22.2) supplies such a proper ideal J on each
component by evaluation at (α,β). Only S, not B, needs to admit that evaluation. -/
theorem separation_of_points (D : Subring K) [IsNoetherianRing D]
    (S : Subalgebra D B) (b : Module.Basis ι K B)
    (p : S) (q : B) (hpq : (p : B) * q = 1)
    (points : ∀ I : Ideal B, I.IsMaximal → ∃ J : Ideal S, J ≠ ⊤ ∧ p ∈ J ∧
      ∀ z : S, (z : B) ∈ I → z ∈ J)
    (f : B →ₗ[K] K) (hb : ∀ (n : ℕ) i, f (q ^ n * b i) ∈ D) :
    f = 0 :=
  separation_vanishing D S b _ q p.property hpq (fun r hr ↦
    Classical.byContradiction fun h ↦
      (exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)).elim fun I hI ↦
        (points I hI.1).elim fun J hJ ↦
          have mem : (1 - p * (⟨r, hr⟩ : S)) ∈ J := hJ.2.2 _ hI.2
          have one : (1 : S) ∈ J := (sub_add_cancel (1 : S) (p * (⟨r, hr⟩ : S))) ▸
            J.add_mem mem (J.mul_mem_right _ hJ.2.1)
          hJ.1 (top_unique fun x _ ↦ (mul_one x) ▸ J.mul_mem_left x one)) f hb

/-- The moving graph rules out non-scalar operators even on a nonreduced
curve. ε evaluates the input parameter y at the output parameter x. -/
theorem graph_scalar (D : Subring K) [IsNoetherianRing D]
    (S : Subalgebra D B) (b : Module.Basis ι K B)
    (p : S) (q : B) (hpq : (p : B) * q = 1)
    (points : ∀ I : Ideal B, I.IsMaximal → ∃ J : Ideal S, J ≠ ⊤ ∧ p ∈ J ∧
      ∀ z : S, (z : B) ∈ I → z ∈ J)
    (y : B) (hy : Algebra.adjoin K ({y} : Set B) = ⊤) (ε : B →ₐ[K] K)
    (f : B →ₗ[K] K)
    (hb : ∀ (n : ℕ) i, f (y * (q ^ n * b i)) - ε y * f (q ^ n * b i) ∈ D) :
    ∀ z : B, f z = ε z * f 1 :=
  have hzero := separation_of_points D S b p q hpq points
    (f.comp (LinearMap.mulLeft K y) - ε y • f) hb
  have gen : ∀ w : B, f (y * w) = ε y * f w := fun w ↦
    sub_eq_zero.mp (LinearMap.congr_fun hzero w)
  fun z ↦
    have hz : z ∈ Algebra.adjoin K ({y} : Set B) := hy.symm ▸ Algebra.mem_top
    have all : ∀ w, f (z * w) = ε z * f w :=
      Algebra.adjoin_induction (p := fun a _ ↦ ∀ w, f (a * w) = ε a * f w)
        (fun _ ha ↦ (Set.mem_singleton_iff.mp ha).symm ▸ gen)
        (fun a w ↦ by rw [← Algebra.smul_def, map_smul, ε.commutes]; rfl)
        (fun a b _ _ ha hb' w ↦ by rw [add_mul, map_add, ha, hb', map_add, add_mul])
        (fun a b _ _ ha hb' w ↦ by rw [mul_assoc, ha, hb', map_mul, mul_assoc]) hz
    (congrArg f (mul_one z)).symm.trans (all 1)

end LiftingProblem.BT3
