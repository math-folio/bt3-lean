module

public import LiftingProblem.BT3Nilpotence
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.SetTheory.Cardinal.Finsupp

/-! # The sharp count at an infinite dimension in §36.3 -/

@[expose] public section

noncomputable section
open Cardinal

namespace LiftingProblem.BT3

universe u
variable {k A ι α : Type u} [Field k] [Ring A] [Algebra k A]

section Coordinates

variable {M N : Type u} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Index the basis by the prescribed dimension. -/
def basisOfRank (hd : Module.rank k M = #ι) : Module.Basis ι k M :=
  let b := Module.Free.chooseBasis k M
  b.reindex (Cardinal.eq.mp (b.mk_eq_rank''.trans hd)).some

/-- The full action of the algebra in fixed coordinates. -/
def coordinates (A : Type u) [Ring A] [Algebra k A] [Module A M] [IsScalarTower k A M]
    (b : Module.Basis ι k M) : A →ₗ[k] Module.End k (ι →₀ k) :=
  b.repr.conj.toLinearMap.comp (Algebra.lsmul k (A:=A) k M).toLinearMap

theorem coordinates_apply (b : Module.Basis ι k M) (a : A) (v : ι →₀ k) :
    coordinates A b a v = b.repr (a • b.repr.symm v) := rfl

/-- Equality of all coordinate matrices upgrades a vector-space isomorphism. -/
def equivOfCoordinates (b : Module.Basis ι k M) (c : Module.Basis ι k N)
    (h : coordinates A b = coordinates A c) : M ≃ₗ[A] N :=
  let e := b.repr.trans c.repr.symm
  have hs : ∀ a : A, ∀ x : M, e (a • x) = a • e x := fun a x ↦
    have hv := LinearMap.congr_fun (LinearMap.congr_fun h a) (b.repr x)
    have hb : b.repr (a • x) = c.repr (a • e x) :=
      (congrArg (fun y ↦ b.repr (a • y)) (b.repr.symm_apply_apply x)).symm.trans hv
    (congrArg c.repr.symm hb).trans (c.repr.symm_apply_apply _)
  LinearEquiv.ofBijective
    (show M →ₗ[A] N from { toFun := e, map_add' := e.map_add, map_smul' := hs }) e.bijective

end Coordinates

variable {J : Type u}

/-- Each algebra basis vector acts by a column-finite matrix. -/
def encode (a : Module.Basis J k A) (r : A →ₗ[k] Module.End k (ι →₀ k)) :
    J × ι → (ι →₀ k) :=
  fun t ↦ r (a t.1) (Finsupp.basisSingleOne t.2)

theorem encode_injective (a : Module.Basis J k A) :
    Function.Injective (encode (ι := ι) a) :=
  fun _ _ h ↦ a.ext fun j ↦ Finsupp.basisSingleOne.ext fun i ↦ congrFun h (j, i)

theorem code_bound (k J ι : Type u) [Field k] [Finite J] [Infinite ι] :
    #(J × ι → (ι →₀ k)) ≤ #k ^ #ι :=
  have hi := aleph0_le_mk ι
  have hκ : #(J × ι) ≤ #ι :=
    (mul_def J ι).symm.le.trans ((mul_le_mul' (mk_lt_aleph0.le.trans hi) le_rfl).trans
      (mul_eq_self hi).le)
  have hq : 2 ≤ #k := Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hr : #(ι →₀ k) ≤ #k ^ #ι :=
    (mk_finsupp_of_infinite ι k).le.trans (max_le ((cantor #ι).le.trans
      (power_le_power_right hq)) (self_le_power _ (one_le_aleph0.trans hi)))
  calc
    _ = #(ι →₀ k) ^ #(J × ι) := (power_def _ _).symm
    _ ≤ (#k ^ #ι) ^ #(J × ι) := power_le_power_right hr
    _ ≤ (#k ^ #ι) ^ #ι := power_le_power_left (power_ne_zero _ (mk_ne_zero k)) hκ
    _ = #k ^ #ι := power_mul.symm.trans (congrArg (fun c : Cardinal ↦ #k ^ c) (mul_eq_self hi))

/-- For every infinite rank, distinguish dimension and cardinality of the underlying set. -/
theorem card_of_rank {X : Type u} [AddCommGroup X] [Module k X] [Infinite ι]
    (hd : Module.rank k X = #ι) : #X = max #ι #k :=
  (mk_congr (basisOfRank hd).repr.toEquiv).trans (mk_finsupp_of_infinite ι k)

/-- The sharp count strictly exceeds the binary count precisely for very large fields. -/
theorem count_strict_iff (k ι : Type u) [Field k] [Infinite ι] :
    2 ^ #ι < #k ^ #ι ↔ 2 ^ #ι < #k :=
  have hi := aleph0_le_mk ι
  ⟨fun h ↦ lt_of_not_ge fun h' ↦ h.not_ge
    ((power_le_power_right h').trans
      (power_mul.symm.trans (congrArg (fun c : Cardinal ↦ 2 ^ c) (mul_eq_self hi))).le),
    fun h ↦ h.trans_le (self_le_power _ (one_le_aleph0.trans hi))⟩

/-- Distinct indices give nonisomorphic modules. -/
def PairwiseNoniso (A : Type u) [Ring A] (X : α → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] : Prop :=
  ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[A] X j)

variable [Infinite ι] [Module.Finite k A]

/-- Upper bound for any family of modules, without an indecomposability hypothesis. -/
theorem count_upper (Y : α → Type u)
    [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)] [∀ i, Module A (Y i)]
    [∀ i, IsScalarTower k A (Y i)]
    (hd : ∀ i, Module.rank k (Y i) = #ι) (hp : PairwiseNoniso A Y) :
    #α ≤ #k ^ #ι :=
  let b := fun i ↦ basisOfRank (hd i)
  let a := Module.Free.chooseBasis k A
  let code := fun i ↦ encode a (coordinates A (b i))
  have hc : Function.Injective code := fun {i j} h ↦
    Classical.byContradiction fun hn ↦ hp i j hn
      ⟨equivOfCoordinates (b i) (b j) (encode_injective a h)⟩
  (mk_le_of_injective hc).trans (code_bound k _ ι)

/-- A common finite module and the specified factorisations give the sharp count.
This leaves construction of the family and verification of those factorisations open. -/
theorem count_of_controlled_family
    (W : Type u) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    [Module.Finite k W] (X : (ι → k) → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, Module A (X i)]
    [∀ i, IsScalarTower k A (X i)] {O : Type*} [Ring O] [NoZeroDivisors O]
    (ρ : ∀ i, Module.End A (X i) →+* O)
    (hd : ∀ i, Module.rank k (X i) = #ι) (hc : ∀ i, Controlled A W (X i))
    (hk : ∀ i f, ρ i f = 0 → Through.{u,u,u,u} W f)
    (he : ∀ i j, i ≠ j → ∀ f : X i →ₗ[A] X j, Through.{u,u,u,u} W f) :
    (∀ i, Indecomposable A (X i)) ∧ PairwiseNoniso A X ∧
    (∀ i, #(X i) = max #ι #k) ∧ #(ι → k) = #k ^ #ι ∧
    ∀ (β : Type u) (Y : β → Type u)
      [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)] [∀ j, Module A (Y j)]
      [∀ j, IsScalarTower k A (Y j)], (∀ j, Module.rank k (Y j) = #ι) →
      PairwiseNoniso A Y → #β ≤ #(ι → k) :=
  haveI : IsArtinian A W := isArtinian_of_tower k (inferInstance : IsArtinian k W)
  haveI : IsNoetherian A W := isNoetherian_of_tower k (inferInstance : IsNoetherian k W)
  haveI : IsNoetherian (Module.End A W) W :=
    isNoetherian_of_tower k (inferInstance : IsNoetherian k W)
  haveI : ∀ i, Nontrivial (X i) := fun i ↦
    let b := basisOfRank (hd i)
    let j := Classical.arbitrary ι
    ⟨b j, 0, b.ne_zero j⟩
  ⟨fun i ↦ indecomposable_of_quotient (ρ i) (hc i) (hk i),
    fun i j hij ⟨e⟩ ↦ (he i j hij e.toLinearMap).not_equiv (hc i),
    fun i ↦ card_of_rank (hd i), (power_def k ι).symm,
    fun _ Y _ _ _ _ hY hP ↦ (count_upper Y hY hP).trans (power_def k ι).le⟩

end LiftingProblem.BT3
