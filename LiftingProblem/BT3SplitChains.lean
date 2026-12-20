module

public import LiftingProblem.BT3SplitSupport

/-! # Equal chain length determines a finite indecomposable at a thin rational point -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Split
open LinearMap Module
universe u
variable {k A X Y : Type u} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y]

theorem linear_of_shift (ε : A →ₐ[k] k) (t : A) (ht : t ∈ RingHom.ker ε)
    (h : RingHom.ker ε ≤ Ideal.span {t} ⊔ (RingHom.ker ε)^2) {m : ℕ}
    (hx : (RingHom.ker ε)^m ≤ annihilator A X) (hy : (RingHom.ker ε)^m ≤ annihilator A Y)
    (F : X →ₗ[k] Y) (hc : ∀ v, F (t • v) = t • F v) :
    ∀ a : A, ∀ v, F (a • v) = a • F v :=
  have comm : ∀ b ∈ Algebra.adjoin k ({t} : Set A), ∀ v, F (b • v) = b • F v :=
    fun _ hb ↦ Algebra.adjoin_induction (p := fun b _ ↦ ∀ v, F (b • v) = b • F v)
      (fun _ e ↦ (Set.mem_singleton_iff.mp e).symm ▸ hc)
      (fun c v ↦ by rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul])
      (fun _ _ _ _ ha hb v ↦ by rw [add_smul, add_smul, map_add, ha, hb])
      (fun _ _ _ _ ha hb v ↦ by rw [mul_smul, mul_smul, ha, hb]) hb
  fun a v ↦
    let ⟨b,hb,he⟩ := approximate ε t ht h m a
    have ex : a • v = b • v := sub_eq_zero.mp ((sub_smul a b v).symm.trans
      (mem_annihilator.mp (hx he) v))
    have ey : a • F v = b • F v := sub_eq_zero.mp ((sub_smul a b _).symm.trans
      (mem_annihilator.mp (hy he) _))
    (congrArg F ex).trans ((comm b hb v).trans ey.symm)

def chain (t : A) (n : ℕ) (φ : Dual k X) (y : Y) : X →ₗ[k] Y where
  toFun v := ∑ i ∈ Finset.range (n+1), φ (t^i • v) • (t^(n-i) • y)
  map_add' v w := by simp only [smul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [RingHom.id_apply, smul_comm _ a v, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem chain_comm (t : A) (n : ℕ) (φ : Dual k X) (y : Y)
    (hx : ∀ x : X, t^(n+1) • x = 0) (hy : t^(n+1) • y = 0) (v : X) :
    chain t n φ y (t • v) = t • chain t n φ y v :=
  calc
    _ = ∑ i ∈ Finset.range n, φ (t^(i+1) • v) • (t^(n-i) • y) := by
      simp only [chain, coe_mk, AddHom.coe_mk, ← mul_smul, ← pow_succ]
      rw [Finset.sum_range_succ, hx, map_zero, zero_smul, add_zero]
    _ = _ := by
      change _ = t • ∑ i ∈ Finset.range (n+1), φ (t^i • v) • (t^(n-i) • y)
      rw [Finset.sum_range_succ', smul_add, smul_comm t (φ _), Nat.sub_zero,
        ← mul_smul, ← pow_succ', hy, smul_zero, add_zero, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have h := Finset.mem_range.mp hi
        rw [smul_comm t (φ _), ← mul_smul, ← pow_succ', show n-(i+1)+1 = n-i by omega]

omit [IsScalarTower k A Y] in
theorem chain_tip (t : A) (n : ℕ) (φ : Dual k X) (y : Y) (x : X)
    (he : φ x = 1) (hz : t • x = 0) :
    chain t n φ y x = t^n • y := by
  change (∑ i ∈ Finset.range (n+1), φ (t^i • x) • (t^(n-i) • y)) = _
  rw [Finset.sum_eq_single 0, pow_zero, one_smul, he, one_smul, Nat.sub_zero]
  · intro i _ hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pow_succ, mul_smul, hz, smul_zero, map_zero, zero_smul]
  · simp

def HasLength (t : A) (n : ℕ) (X : Type u) [AddCommGroup X] [Module A X] : Prop :=
  (∀ v : X, t^(n+1) • v = 0) ∧ ∃ x : X, t^n • x ≠ 0

omit [Module k X] [IsScalarTower k A X] in
theorem length_exists (I : Ideal A) (t : A) (ht : t ∈ I) {m : ℕ}
    (hx : I^m ≤ annihilator A X) (h : Nontrivial X) :
    ∃ n : Fin m, HasLength t n.val X :=
  letI := Classical.propDecidable
  have hm := mem_annihilator.mp (hx (Ideal.pow_mem_pow ht m))
  have ex : ∃ n : ℕ, ∀ x : X, t^n • x = 0 := ⟨m,hm⟩
  have nz : Nat.find ex ≠ 0 := fun e ↦
    let ⟨v,hv⟩ := exists_ne (0 : X)
    hv (by simpa only [e,pow_zero,one_smul] using Nat.find_spec ex v)
  let ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have lt : n < Nat.find ex := hn.symm ▸ Nat.lt_succ_self n
  ⟨⟨n,lt.trans_le (Nat.find_min' ex hm)⟩,by simpa only [hn] using Nat.find_spec ex,
    not_forall.mp (Nat.find_min ex lt)⟩

theorem tip_map (ε : A →ₐ[k] k) (t : A) (ht : t ∈ RingHom.ker ε)
    (h : RingHom.ker ε ≤ Ideal.span {t} ⊔ (RingHom.ker ε)^2) {m n : ℕ}
    (hx : (RingHom.ker ε)^m ≤ annihilator A X) (hy : (RingHom.ker ε)^m ≤ annihilator A Y)
    (lx : HasLength t n X) (ly : HasLength t n Y) (x : X) (nx : t^n • x ≠ 0) (y : Y) :
    ∃ F : X →ₗ[A] Y, F (t^n • x) = t^n • y :=
  let ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k nx
  let F := chain t n φ y
  have lin := linear_of_shift ε t ht h hx hy F (chain_comm t n φ y lx.1 (ly.1 y))
  ⟨{ toFun := F, map_add' := F.map_add, map_smul' := lin },
    chain_tip t n φ y _ hφ (by rw [← mul_smul, ← pow_succ', lx.1])⟩

include k in
theorem fixed_bijective [Module.Finite k X] (h : Indecomposable A X)
    (T : Module.End A X) (x : X) (hx : x ≠ 0) (he : T x = x) :
    Function.Bijective T :=
  haveI : IsArtinian A X := isArtinian_of_tower k inferInstance
  haveI : IsNoetherian A X := isNoetherian_of_tower k inferInstance
  have hi : Function.Injective T := (fitting h T).resolve_right fun ⟨n,hn⟩ ↦
    hx (((pow_apply_eq_iterate T n x).trans (Function.iterate_fixed he n)).symm.trans
      (LinearMap.congr_fun hn x))
  ⟨hi,LinearMap.surjective_of_injective (f := T.restrictScalars k) hi⟩

theorem same_length [Module.Finite k X] [Module.Finite k Y]
    (ε : A →ₐ[k] k) (t : A) (ht : t ∈ RingHom.ker ε)
    (h : RingHom.ker ε ≤ Ideal.span {t} ⊔ (RingHom.ker ε)^2) {m n : ℕ}
    (hx : (RingHom.ker ε)^m ≤ annihilator A X) (hy : (RingHom.ker ε)^m ≤ annihilator A Y)
    (lx : HasLength t n X) (ly : HasLength t n Y)
    (ix : Indecomposable A X) (iy : Indecomposable A Y) : Nonempty (X ≃ₗ[A] Y) :=
  let ⟨x,nx⟩ := lx.2
  let ⟨y,ny⟩ := ly.2
  let ⟨F,hF⟩ := tip_map ε t ht h hx hy lx ly x nx y
  let ⟨G,hG⟩ := tip_map ε t ht h hy hx ly lx y ny x
  have bx := fixed_bijective (k := k) ix (G.comp F) _ nx ((congrArg G hF).trans hG)
  have by' := fixed_bijective (k := k) iy (F.comp G) _ ny ((congrArg F hG).trans hF)
  ⟨LinearEquiv.ofBijective F ⟨fun _ _ e ↦ bx.1 (congrArg G e), fun z ↦
    let ⟨v,hv⟩ := by'.2 z
    ⟨G v,hv⟩⟩⟩

end LiftingProblem.BT3.Split
