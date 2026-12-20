module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.LinearAlgebra.Projection

/-!
# Images of intertwiners in the third Brauer–Thrall problem

For the application, A is the algebra over k(x,y), σ interchanges x and y,
and V is the x-copy of a moving module of least dimension.  We work with
semilinear self-maps on that copy.  No commutativity of A is assumed.
-/

@[expose] public section

namespace LiftingProblem.BT3

open Module LinearMap Submodule

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

variable {σ : A →+* A} [RingHomInvPair σ σ]

/-- No isomorphism to the twist, but each proper submodule is isomorphic to its twist. -/
def MinimalTwist (σ : A →+* A) [RingHomInvPair σ σ] (V : Type*) [AddCommGroup V]
    [Module A V] : Prop :=
  (¬ Nonempty (V ≃ₛₗ[σ] V)) ∧
    ∀ B : Submodule A V, B ≠ ⊤ → Nonempty (B ≃ₛₗ[σ] B)

/-- The endomorphism radical applied to the module, as an A-submodule. -/
noncomputable def radicalImage (A V : Type*) [Ring A] [AddCommGroup V] [Module A V] :
    Submodule A V :=
  ⨆ f : ↥(Ring.jacobson (Module.End A V)), LinearMap.range f.val

theorem range_le_radicalImage {f : Module.End A V} (hf : f ∈ Ring.jacobson (Module.End A V)) :
    LinearMap.range f ≤ radicalImage A V :=
  le_iSup (fun g : ↥(Ring.jacobson (Module.End A V)) ↦ LinearMap.range g.val) ⟨f, hf⟩

/-- A Jacobson test valid for noncommutative rings. -/
theorem radical_of_left_nil {R : Type*} [Ring R] {f : R}
    (h : ∀ g : R, IsNilpotent (g * f)) : f ∈ Ring.jacobson R :=
  (Ideal.jacobson_bot (R := R)) ▸
    (show f ∈ (⊥ : Ideal R).jacobson from Ideal.mem_jacobson_iff.mpr fun g ↦
      (h g).isUnit_one_add.exists_left_inv.elim fun z hz ↦
        ⟨z, (Submodule.mem_bot _).mpr (sub_eq_zero.mpr (by simpa only [mul_add, mul_one,
          mul_assoc, add_comm] using hz))⟩)

/-- A complemented submodule of a minimal moving module is trivial or total. -/
theorem MinimalTwist.noSplitting (h : MinimalTwist σ V) {P Q : Submodule A V}
    (hc : IsCompl P Q) : P = ⊤ ∨ Q = ⊤ :=
  or_iff_not_imp_left.mpr fun hp ↦ Classical.byContradiction fun hq ↦
    (h.2 P hp).elim fun u ↦ (h.2 Q hq).elim fun v ↦
      let g : P × Q →ₛₗ[σ] P × Q :=
        { toFun := Prod.map u v
          map_add' := fun a b ↦ Prod.ext (map_add u a.1 b.1) (map_add v a.2 b.2)
          map_smul' := fun r a ↦ Prod.ext (u.map_smulₛₗ r a.1) (v.map_smulₛₗ r a.2) }
      let e : (P × Q) ≃ₛₗ[σ] P × Q := LinearEquiv.ofBijective g (u.bijective.prodMap v.bijective)
      let s := P.prodEquivOfIsCompl Q hc
      h.1 ⟨(s.symm.trans e).trans s⟩

/-- Fitting decomposition on the module over the two-parameter field. -/
theorem MinimalTwist.nonSurjNil [IsArtinian A V] [IsNoetherian A V] (h : MinimalTwist σ V)
    (f : Module.End A V) (hf : ¬ Function.Surjective f) : IsNilpotent f :=
  (f.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists.elim
    fun n hn ↦
      have hns : ¬ Function.Surjective ⇑(f ^ n) :=
        match n, hn.2 with
        | m+1, _ => (pow_succ' f m).symm ▸
          (show ¬ Function.Surjective ⇑(f * f ^ m) from fun hs ↦
            hf (Function.Surjective.of_comp (f := ⇑f) (g := ⇑(f ^ m)) hs))
      ⟨n, LinearMap.ker_eq_top.mp ((h.noSplitting hn.1).resolve_right
        (fun he ↦ hns (LinearMap.range_eq_top.mp he)))⟩

theorem MinimalTwist.nonSurjRad [IsArtinian A V] [IsNoetherian A V] (h : MinimalTwist σ V)
    (f : Module.End A V) (hf : ¬ Function.Surjective f) :
    f ∈ Ring.jacobson (Module.End A V) := radical_of_left_nil fun g ↦
      h.nonSurjNil (g * f) fun hs ↦
        have hi : Function.Injective (g ∘ f) :=
          IsNoetherian.injective_of_surjective_endomorphism (g * f) hs
        hf (IsArtinian.surjective_of_injective_endomorphism f hi.of_comp)

/-- §36.1. With input and output related by the field involution, every
intertwiner lands in J(End V)V. This is an inclusion for actual images. -/
theorem MinimalTwist.range_le [IsArtinian A V] [IsNoetherian A V]
    (h : MinimalTwist σ V) (F : V →ₛₗ[σ] V) :
    F.range ≤ radicalImage A V :=
  have hproper : F.range ≠ ⊤ := fun ht ↦
    have hs := LinearMap.range_eq_top.mp ht
    have hi : Function.Injective (F ∘ F) :=
      IsNoetherian.injective_of_surjective_endomorphism (F.comp F : V →ₗ[A] V) (hs.comp hs)
    h.1 ⟨LinearEquiv.ofBijective F ⟨hi.of_comp, hs⟩⟩
  (h.2 _ hproper).elim fun e ↦
    let g : V →ₗ[A] F.range := e.toLinearMap.comp F.rangeRestrict
    have hg : Function.Surjective g :=
      e.surjective.comp (LinearMap.range_eq_top.mp F.range_rangeRestrict)
    let f : Module.End A V := F.range.subtype.comp g
    have hf : ¬ Function.Surjective f := fun hs ↦
      hproper (top_unique fun v _ ↦ (hs v).elim fun w hw ↦ hw ▸ (g w).property)
    fun v hv ↦ (hg ⟨v, hv⟩).elim fun w hw ↦
      range_le_radicalImage (h.nonSurjRad f hf) (LinearMap.mem_range.mpr ⟨w, congrArg Subtype.val hw⟩)

theorem MinimalTwist.nontrivial (h : MinimalTwist σ V) : Nontrivial V :=
  not_subsingleton_iff_nontrivial.mp fun _hs ↦
    h.1 ⟨LinearEquiv.ofBijective (0 : V →ₛₗ[σ] V) (Function.bijective_of_subsingleton _)⟩

theorem radicalImage_ne_top [Nontrivial V] [Module.Finite (Module.End A V) V] :
    radicalImage A V ≠ ⊤ :=
  fun ht ↦ (Submodule.jacobson_smul_lt_top (⊤ : Submodule (Module.End A V) V)).not_ge
    fun x _ ↦
      Submodule.iSup_induction (motive := fun v ↦ v ∈ Ring.jacobson (Module.End A V) •
          (⊤ : Submodule (Module.End A V) V)) (fun g : ↥(Ring.jacobson (Module.End A V)) ↦
        LinearMap.range g.val) (show x ∈ radicalImage A V from ht.symm ▸ Submodule.mem_top)
        (fun g _ hx ↦ (LinearMap.mem_range.mp hx).elim fun w hw ↦
          hw ▸ Submodule.smul_mem_smul g.property (Submodule.mem_top (x := w)))
        (zero_mem _) (fun _ _ ↦ add_mem)

/-- §36.2. The restriction of every map into a proper submodule is radical
on that submodule. No choice of a decomposition into indecomposables is needed. -/
theorem MinimalTwist.restriction_mem_radical [IsArtinian A V] [IsNoetherian A V]
    (h : MinimalTwist σ V) {B : Submodule A V} (hb : B ≠ ⊤) (p : V →ₗ[A] B) :
    p.comp B.subtype ∈ Ring.jacobson (Module.End A B) :=
  radical_of_left_nil fun g ↦
    let f : Module.End A V := B.subtype.comp (g.comp p)
    let u : Module.End A B := g * p.comp B.subtype
    have hn := h.nonSurjNil f fun hs ↦
      hb (top_unique fun v _ ↦ (hs v).elim fun w hw ↦ hw ▸ (g (p w)).property)
    have hc : Function.Semiconj B.subtype u f := fun _ ↦ rfl
    hn.elim fun n he ↦ ⟨n, LinearMap.ext fun v ↦ B.injective_subtype
      (show B.subtype ((u ^ n) v) = B.subtype (0 : B) from
        (congrArg B.subtype (pow_apply_eq_iterate u n v)).trans
          ((hc.iterate_right n v).trans ((pow_apply_eq_iterate f n (B.subtype v)).symm.trans
            ((LinearMap.congr_fun he _).trans (map_zero B.subtype).symm))))⟩

/-- Every map from the controlling submodule into V still lands in it. -/
theorem MinimalTwist.from_radicalImage [IsArtinian A V] [IsNoetherian A V]
    [Module.Finite (Module.End A V) V] (h : MinimalTwist σ V)
    (g : radicalImage A V →ₗ[A] V) : g.range ≤ radicalImage A V :=
  haveI := h.nontrivial
  let W := radicalImage A V
  have hW : W ≠ ⊤ := radicalImage_ne_top
  fun _y hy ↦ (LinearMap.mem_range.mp hy).elim fun v hv ↦ hv ▸
    Submodule.iSup_induction' (fun f : ↥(Ring.jacobson (Module.End A V)) ↦ LinearMap.range f.val)
      (motive := fun x hx ↦ g ⟨x, hx⟩ ∈ W)
      (fun f _x hx ↦ (LinearMap.mem_range.mp hx).elim fun z hz ↦
        let p := f.val.codRestrict W fun a ↦ range_le_radicalImage f.property
            (LinearMap.mem_range_self f.val a)
        have hi : ¬ Function.Injective p := fun hp ↦
          have hs := IsArtinian.surjective_of_injective_endomorphism
            (W.subtype.comp p) (W.injective_subtype.comp hp)
          hW (top_unique fun w _ ↦ (hs w).elim fun u hu ↦ hu ▸ (p u).property)
        have hn : ¬ Function.Surjective (g.comp p) := fun hg ↦
          have hinj : Function.Injective (g ∘ p) :=
            IsNoetherian.injective_of_surjective_endomorphism (g.comp p) hg
          hi hinj.of_comp
        range_le_radicalImage (h.nonSurjRad (g.comp p) hn) (LinearMap.mem_range.mpr
          ⟨z, congrArg g (Subtype.ext hz)⟩))
      (show g 0 ∈ W from (map_zero g).symm ▸ zero_mem W)
      (fun x y hx hy px py ↦
        show g (⟨x,hx⟩ + ⟨y,hy⟩) ∈ W from (map_add g _ _).symm ▸ W.add_mem px py)
      v.property

/-- A twist that changes an Artinian module already changes a minimal submodule.
This assertion concerns the involution alone. It does not assert that this
submodule is defined over a one-variable subfield. -/
theorem exists_minimalTwist [IsArtinian A V] (h : ¬ Nonempty (V ≃ₛₗ[σ] V)) :
    ∃ P : Submodule A V, MinimalTwist σ P :=
  let S : Set (Submodule A V) := {P | ¬ Nonempty (P ≃ₛₗ[σ] P)}
  have ht : (⊤ : Submodule A V) ∈ S :=
    fun ⟨e⟩ ↦ h ⟨(Submodule.topEquiv.symm.trans e).trans Submodule.topEquiv⟩
  (wellFounded_lt.has_min S ⟨⊤, ht⟩).elim fun P ⟨hp, hmin⟩ ↦
    ⟨P, hp, fun B hb ↦
      let u := B.equivMapOfInjective P.subtype P.injective_subtype
      have hlt : B.map P.subtype < P :=
        (Submodule.map_strictMono_of_injective P.injective_subtype hb.lt_top).trans_eq
          P.map_subtype_top
      have hn : Nonempty (B.map P.subtype ≃ₛₗ[σ] B.map P.subtype) :=
        Classical.byContradiction fun hn ↦ hmin _ hn hlt
      hn.elim fun e ↦ ⟨(u.trans e).trans u.symm⟩⟩

/-- The two conclusions of §36.2 before localization, together with the
strict dimension drop (measured by ordinary length) and the image bound. -/
theorem MinimalTwist.genericControl (k : Type*) [Field k] [Algebra k A] [Module k V]
    [IsScalarTower k A V] [Module.Finite k V] (h : MinimalTwist σ V) :
    let W := radicalImage A V
    Module.length A W < Module.length A V ∧
    (∀ F : V →ₛₗ[σ] V, F.range ≤ W) ∧
    (∀ g : W →ₗ[A] V, g.range ≤ W) ∧
    (∀ p : V →ₗ[A] W, p.comp W.subtype ∈ Ring.jacobson (Module.End A W)) :=
  haveI := h.nontrivial
  haveI : IsArtinian A V := isArtinian_of_tower k (inferInstance : IsArtinian k V)
  haveI : IsNoetherian A V := isNoetherian_of_tower k (inferInstance : IsNoetherian k V)
  haveI := Module.Finite.of_restrictScalars_finite k (Module.End A V) V
  ⟨Submodule.length_lt radicalImage_ne_top, h.range_le, h.from_radicalImage,
    h.restriction_mem_radical radicalImage_ne_top⟩

end LiftingProblem.BT3
