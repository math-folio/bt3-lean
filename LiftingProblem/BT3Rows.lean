module

public import LiftingProblem.BT3Count

/-! # Passing from the last rows to the endomorphism quotient (BT3 §36.2–3) -/

@[expose] public section

namespace LiftingProblem.BT3

universe u v w

section Representatives

variable {E : Type u} {Z : Type v} {O : Type w} [Ring E] [Ring Z] [Ring O]

/-- Representatives in Z have two actions, on the module and on the residue
ring. If they cover E modulo I, their residue descends to all of E. -/
theorem descend_residue (I : Ideal E) [I.IsTwoSided] (r : Z →+* E) (π : Z →+* O)
    (he : ∀ x : E, ∃ a : Z, x - r a ∈ I) (hk : ∀ a, r a ∈ I ↔ π a = 0) :
    ∃ q : E →+* O, q.comp r = π ∧ (∀ x, q x = 0 ↔ x ∈ I) :=
  let a := fun x ↦ (he x).choose
  have ha : ∀ x, x - r (a x) ∈ I := fun x ↦ (he x).choose_spec
  have hu : ∀ x z, x - r z ∈ I → π (a x) = π z := fun x z hz ↦
    have hs : r (a x - z) ∈ I := (map_sub r _ _).symm ▸
      ((sub_sub_sub_cancel_left (r z) (r (a x)) x) ▸ I.sub_mem hz (ha x))
    sub_eq_zero.mp ((map_sub π _ _).symm.trans ((hk _).mp hs))
  have hmul : ∀ x y, x * y - r (a x * a y) ∈ I := fun x y ↦
    have h₁ : x * y - r (a x) * y ∈ I := (sub_mul x (r (a x)) y) ▸ I.mul_mem_right y (ha x)
    have h₂ : r (a x) * y - r (a x) * r (a y) ∈ I :=
      (mul_sub (r (a x)) y (r (a y))) ▸ I.mul_mem_left _ (ha y)
    (map_mul r _ _).symm ▸ ((sub_add_sub_cancel (x*y) (r (a x)*y) (r (a x)*r (a y))) ▸ I.add_mem h₁ h₂)
  have hadd : ∀ x y, x + y - r (a x + a y) ∈ I := fun x y ↦
    (map_add r _ _).symm ▸ ((sub_add_sub_comm x (r (a x)) y (r (a y))) ▸ I.add_mem (ha x) (ha y))
  have hrefl : ∀ z, π (a (r z)) = π z := fun z ↦
    hu _ z ((sub_self (r z)).symm ▸ I.zero_mem)
  let q : E →+* O := {
    toFun := fun x ↦ π (a x)
    map_zero' := (congrArg (fun x ↦ π (a x)) (map_zero r).symm).trans
      ((hrefl 0).trans (map_zero π))
    map_one' := (congrArg (fun x ↦ π (a x)) (map_one r).symm).trans
      ((hrefl 1).trans (map_one π))
    map_mul' := fun x y ↦ (hu _ _ (hmul x y)).trans (map_mul π _ _)
    map_add' := fun x y ↦ (hu _ _ (hadd x y)).trans (map_add π _ _) }
  ⟨q, RingHom.ext hrefl, fun x ↦
    ⟨fun h ↦ (sub_add_cancel x (r (a x))) ▸ I.add_mem (ha x) ((hk _).mpr h),
      fun h ↦ (hk _).mp ((sub_sub_cancel x (r (a x))) ▸ I.sub_mem h (ha x))⟩⟩

end Representatives

section Images

variable {A X Y W I : Type u} [Ring A] [AddCommGroup W] [Module A W]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {U : Submodule A Y}

/-- Every map from W lands in U. -/
def Receives (W : Type u) [AddCommGroup W] [Module A W] (U : Submodule A Y) : Prop :=
  ∀ g : W →ₗ[A] Y, ∀ w, g w ∈ U

theorem Receives.sum (h : Receives W U) (g : (I →₀ W) →ₗ[A] Y) (v : I →₀ W) : g v ∈ U :=
  Finsupp.induction_linear (motive := fun y ↦ g y ∈ U) v
    ((map_zero g).symm ▸ U.zero_mem)
    (fun x y hx hy ↦ (map_add g x y).symm ▸ U.add_mem hx hy)
    (fun i w ↦ h (g.comp (Finsupp.lsingle i)) w)

theorem Receives.through_iff (h : Receives W U) (e : U ≃ₗ[A] (I →₀ W))
    (f : X →ₗ[A] Y) : Through.{u,u,u,u} W f ↔ ∀ x, f x ∈ U :=
  ⟨fun ⟨_, a, b, hf⟩ x ↦ (LinearMap.congr_fun hf x).symm ▸ h.sum b (a x),
    fun hf ↦
      let c := f.codRestrict U hf
      ⟨I, e.toLinearMap.comp c, U.subtype.comp e.symm.toLinearMap,
        LinearMap.ext fun x ↦ congrArg U.subtype (e.symm_apply_apply (c x)).symm⟩⟩

theorem Receives.invariant (h : Receives W U) (e : U ≃ₗ[A] (I →₀ W))
    (f : Module.End A Y) {x : Y} (hx : x ∈ U) : f x ∈ U :=
  let g := f.comp (U.subtype.comp e.symm.toLinearMap)
  let v := (⟨x, hx⟩ : U)
  have he : g (e v) = f x := congrArg (f.comp U.subtype) (e.symm_apply_apply v)
  he ▸ h.sum g (e v)

/-- Endomorphisms landing in U form a two-sided ideal. -/
def imageIdeal (h : Receives W U) (e : U ≃ₗ[A] (I →₀ W)) : Ideal (Module.End A Y) where
  carrier := {f | ∀ x, f x ∈ U}
  zero_mem' := fun _ ↦ U.zero_mem
  add_mem' := fun hf hg x ↦ U.add_mem (hf x) (hg x)
  smul_mem' := fun f _ hg x ↦ h.invariant e f (hg x)

instance imageIdeal_twoSided (h : Receives W U) (e : U ≃ₗ[A] (I →₀ W)) :
    (imageIdeal h e).IsTwoSided where
  mul_mem_of_left := fun f hg x ↦ hg (f x)

/-- A finite domain uses finitely many columns even if the target has
arbitrary multiplicity. This assertion is not used for maps out of the large modules. -/
theorem finite_columns [Module.Finite A W] (g : W →ₗ[A] (I →₀ W))
    (p : (I →₀ W) →ₗ[A] W) (J : Ideal (Module.End A W)) [J.IsTwoSided]
    (hp : ∀ i : I, p.comp (Finsupp.lsingle i) ∈ J) : p.comp g ∈ J :=
  letI := Classical.typeDecidableEq I
  match Module.Finite.exists_fin (R := A) (M := W) with
  | ⟨n, v, hv⟩ =>
    let s := Finset.univ.biUnion fun j : Fin n ↦ (g (v j)).support
    let term := fun i : I ↦ (p.comp (Finsupp.lsingle i)).comp ((Finsupp.lapply i).comp g)
    have ht : ∑ i ∈ s, term i ∈ J :=
      J.sum_mem fun i _ ↦ J.mul_mem_right ((Finsupp.lapply i).comp g) (hp i)
    have he : p.comp g = ∑ i ∈ s, term i :=
      LinearMap.ext_on_range hv fun j ↦
        let y := g (v j)
        have hsub : y.support ⊆ s := fun _ hi ↦
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩
        have heq : y = ∑ i ∈ s, Finsupp.single i (y i) :=
          (Finsupp.sum_single y).symm.trans (Finsupp.sum_of_support_subset y hsub
            Finsupp.single fun i _ ↦ Finsupp.single_zero i)
        (congrArg p heq).trans ((map_sum p _ s).trans (LinearMap.sum_apply s term (v j)).symm)
    he.symm ▸ ht

/-- The constant columns W → U → Y. -/
noncomputable def column (e : U ≃ₗ[A] (I →₀ W)) (i : I) : W →ₗ[A] Y :=
  (U.subtype.comp e.symm.toLinearMap).comp (Finsupp.lsingle i)

/-- The two statements of (36.2) on individual copies suffice. -/
theorem Receives.controlled [Module.Finite A W] (h : Receives W U)
    (e : U ≃ₗ[A] (I →₀ W))
    (hp : ∀ (p : Y →ₗ[A] W) (i : I), p.comp (column e i) ∈ Ring.jacobson (Module.End A W)) :
    Controlled A W Y :=
  fun p g ↦
    let a := g.codRestrict U (h g)
    let a' := e.toLinearMap.comp a
    let b := p.comp (U.subtype.comp e.symm.toLinearMap)
    have he : b.comp a' = p.comp g := LinearMap.ext fun x ↦
      congrArg (p.comp U.subtype) (e.symm_apply_apply (a x))
    he ▸ finite_columns a' b _ (hp p)

end Images

open Cardinal

variable {A k ι : Type u} [Ring A] [Field k] [Algebra k A] [Module.Finite k A] [Infinite ι]

/-- Last-row reduction for §36.3. The ring Z models the integral matrices,
π their residue in a domain, and U the first rows. Inputs are the conclusions
of the two localized linear systems and scalar separation, not an assumed
quotient of the large endomorphism ring. -/
theorem count_from_rows
    (W : Type u) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    [Module.Finite k W] (X : (ι → k) → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, Module A (X i)]
    [∀ i, IsScalarTower k A (X i)] {O : Type v} [Ring O] [NoZeroDivisors O]
    {Z : Type w} [Ring Z] (π : Z →+* O) (r : ∀ i, Z →+* Module.End A (X i))
    {I : (ι → k) → Type u} (U : ∀ i, Submodule A (X i))
    (e : ∀ i, U i ≃ₗ[A] (I i →₀ W))
    (hd : ∀ i, Module.rank k (X i) = #ι) (hw : ∀ i, Receives W (U i))
    (hp : ∀ i (p : X i →ₗ[A] W) (j : I i),
      p.comp (column (e i) j) ∈ Ring.jacobson (Module.End A W))
    (hl : ∀ i (f : Module.End A (X i)), ∃ z : Z, ∀ x, (f - r i z) x ∈ U i)
    (hk : ∀ i z, (∀ x, r i z x ∈ U i) ↔ π z = 0)
    (he : ∀ i j, i ≠ j → ∀ (f : X i →ₗ[A] X j) x, f x ∈ U j) :
    (∀ i, Indecomposable A (X i)) ∧ PairwiseNoniso A X ∧
    (∀ i, #(X i) = max #ι #k) ∧ #(ι → k) = #k ^ #ι ∧
    (∀ i, (imageIdeal (hw i) (e i)) ^ ((Module.length A W).toNat + 1) = ⊥) ∧
    (∀ i, ∃ q : Module.End A (X i) →+* O, q.comp (r i) = π ∧
      (∀ f, q f = 0 ↔ Through.{u,u,u,u} W f) ∧
      (Function.Surjective π → Ring.jacobson O = ⊥ →
        Ring.jacobson (Module.End A (X i)) = RingHom.ker q)) ∧
    ∀ (β : Type u) (Y : β → Type u)
      [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)] [∀ j, Module A (Y j)]
      [∀ j, IsScalarTower k A (Y j)], (∀ j, Module.rank k (Y j) = #ι) →
      PairwiseNoniso A Y → #β ≤ #(ι → k) :=
  haveI : IsArtinian A W := isArtinian_of_tower k (inferInstance : IsArtinian k W)
  haveI : IsNoetherian A W := isNoetherian_of_tower k (inferInstance : IsNoetherian k W)
  haveI : IsNoetherian (Module.End A W) W :=
    isNoetherian_of_tower k (inferInstance : IsNoetherian k W)
  haveI : Module.Finite A W := Module.Finite.of_restrictScalars_finite k A W
  have hc := fun i ↦ (hw i).controlled (e i) (hp i)
  have hm := fun i ↦ descend_residue (imageIdeal (hw i) (e i)) (r i) π (hl i) (hk i)
  let q := fun i ↦ (hm i).choose
  have hq : ∀ i, (q i).comp (r i) = π := fun i ↦ (hm i).choose_spec.1
  have hiff : ∀ i f, q i f = 0 ↔ Through.{u,u,u,u} W f := fun i f ↦
    ((hm i).choose_spec.2 f).trans ((hw i).through_iff (e i) f).symm
  have hth := fun i f ↦ (hiff i f).mp
  have hcount := count_of_controlled_family W X q hd hc hth
    fun i j hij f ↦ ((hw j).through_iff (e j) f).mpr (he i j hij f)
  have hsur : Function.Surjective π → ∀ i, Function.Surjective (q i) :=
    fun h i x ↦
      match h x with
      | ⟨z, hz⟩ => ⟨r i z, (DFunLike.congr_fun (hq i) z).trans hz⟩
  match hcount with
  | ⟨hdc, hns, hcard, hsize, hub⟩ =>
    ⟨hdc, hns, hcard, hsize,
      fun i ↦ ideal_pow_zero (hc i) fun f hf ↦ ((hw i).through_iff (e i) f).mpr hf,
      fun i ↦ ⟨q i, hq i, hiff i,
        fun h hs ↦ radical_eq_kernel (q i) (hsur h i) hs (hc i) (hth i)⟩, hub⟩

end LiftingProblem.BT3
