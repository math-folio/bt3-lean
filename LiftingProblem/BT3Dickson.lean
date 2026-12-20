module
public import Mathlib.Order.WellQuasiOrder
public import LiftingProblem.BT3FiniteCriterion

/-! # A1. A discrete bound for an integral quadratic form on multiplicities

Subtract twice the linear size, minimize on each finite lower box, and
compare the one-step decreases at two minimizers by Dickson's lemma. -/
@[expose] public section
namespace LiftingProblem.BT3.FinitePart
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace DiscreteBound
variable (B : (ι → ℕ) →+ (ι → ℕ) →+ ℤ) (w : (ι → ℕ) →+ ℕ)

def energy (x : ι → ℕ) : ℤ := B x x - 2 * (w x : ℤ)

def slack (x : ι → ℕ) (i : ι) : ℤ :=
  let e : ι → ℕ := Pi.single i 1
  B e e + 2 * (w e : ℤ) - (B x e + B e x)

def minima : Set (ι → ℕ) :=
  {x | ∀ y ≤ x, energy B w x ≤ energy B w y}

omit [Fintype ι] in
theorem nonnegative {x : ι → ℕ} (hx : x ∈ minima B w) (i : ι) (hi : 0 < x i) :
    0 ≤ slack B w x i := by
  let e : ι → ℕ := Pi.single i 1
  have le : e ≤ x := fun j ↦ by
    by_cases h : j = i
    · subst j
      rw [show e i = 1 from Pi.single_eq_same _ _]
      exact hi
    · rw [show e j = 0 from Pi.single_eq_of_ne h _]
      exact Nat.zero_le _
  obtain ⟨y,hy⟩ := exists_add_of_le le
  have m := hx y (hy.symm ▸ le_add_self (a := y) (b := e))
  change 0 ≤ B e e + 2 * (w e : ℤ) - (B x e + B e x)
  simp only [hy,energy,map_add,AddMonoidHom.add_apply,Nat.cast_add] at m ⊢
  omega

theorem diagonal_nonpos (z : ι → ℕ)
    (h : ∀ i, 0 < z i → B z (Pi.single i 1) + B (Pi.single i 1) z ≤ 0) :
    B z z ≤ 0 := by
  have e : ∑ i, z i • (Pi.single i 1 : ι → ℕ) = z := by
    exact (Finset.sum_congr rfl fun i _ ↦ show z i • (Pi.single i 1 : ι → ℕ) =
      Pi.single i (z i) from by
        funext j
        simp only [Pi.smul_apply,Pi.single_apply,smul_eq_mul]
        split <;> simp).trans (Finset.univ_sum_single z)
  have le : ∑ i, ((z i : ℤ) * (B z (Pi.single i 1) + B (Pi.single i 1) z)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by
      by_cases hz : z i = 0
      · simp only [hz,Nat.cast_zero,zero_mul,le_refl]
      · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i (Nat.pos_of_ne_zero hz))
  have eq : B z (∑ i, z i • (Pi.single i 1 : ι → ℕ)) +
      B (∑ i, z i • (Pi.single i 1 : ι → ℕ)) z ≤ 0 := by
    simp only [map_sum,AddMonoidHom.finsetSum_apply,map_nsmul,AddMonoidHom.smul_apply]
    simpa only [nsmul_eq_mul,mul_add,Finset.sum_add_distrib] using le
  rw [e] at eq
  omega


theorem minima_finite (pos : ∀ z ≠ 0, 0 < B z z) : (minima B w).Finite := by
  apply Set.not_infinite.mp
  intro inf
  let e := Set.Infinite.natEmbedding _ inf
  let g := fun j ↦ ((e j).val,fun i ↦ (slack B w (e j).val i).toNat)
  obtain ⟨a,b,lt,h⟩ := wellQuasiOrdered_le g
  let x := (e a).val
  let y := (e b).val
  have le : x ≤ y := h.1
  obtain ⟨z,hz⟩ := exists_add_of_le le
  have ne : z ≠ 0 := fun ez ↦ lt.ne (e.injective (Subtype.ext
    (show y = x by rw [hz,ez,add_zero]).symm))
  apply (pos z ne).not_ge
  apply diagonal_nonpos
  intro i hi
  have py : 0 < y i := by rw [hz,Pi.add_apply]; exact Nat.add_pos_right _ hi
  have sy : 0 ≤ slack B w y i := nonnegative B w (e b).property i py
  have hs : (slack B w x i).toNat ≤ (slack B w y i).toNat := h.2 i
  have d : slack B w x i ≤ slack B w y i := by omega
  simp only [hz,slack,map_add,AddMonoidHom.add_apply] at d
  omega

theorem bounded (pos : ∀ z ≠ 0, 0 < B z z) :
    ∃ N : ℕ, ∀ x, B x x ≤ w x → w x ≤ N := by
  obtain ⟨m,hm⟩ := ((minima_finite B w pos).image (energy B w)).bddBelow
  refine ⟨(-m).toNat,fun x hx ↦ ?_⟩
  have fin : (Set.Iic x).Finite :=
    Finite.of_injective (fun y : Set.Iic x ↦ fun i ↦ (⟨y.val i,Nat.lt_succ_of_le
      ((Set.mem_Iic.mp y.property) i)⟩ : Fin (x i+1)))
      (fun _ _ e ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun e i)))
  obtain ⟨y,hy,le⟩ := Set.exists_min_image (Set.Iic x) (energy B w) fin
    ⟨x,Set.mem_Iic.mpr le_rfl⟩
  have mem : y ∈ minima B w := fun z hz ↦ le z (hz.trans (Set.mem_Iic.mp hy))
  have h : m ≤ energy B w x := (hm ⟨y,mem,rfl⟩).trans (le x (Set.mem_Iic.mpr le_rfl))
  unfold energy at h
  omega

end DiscreteBound
end LiftingProblem.BT3.FinitePart
