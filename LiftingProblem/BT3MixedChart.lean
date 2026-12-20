module

public import LiftingProblem.BT3ClearPole
public import Mathlib.RingTheory.Adjoin.FG

/-! # Simultaneous charts on all components of a mixed relation -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked
open Polynomial

universe u
variable {k K B : Type u} [Field k] [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]

abbrev Mark := Option (Index (Fin 5))

structure Prepared (k K B : Type u) [Field k] [Field K] [CommRing B]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    (t : K) (σ : K →ₐ[k] B) (T : Subalgebra k K) where
  C : Chart k K (Fin 5)
  same : C.t = t
  contains : T ≤ C.R
  fg : ∀ i, (C.D i).FG
  S : ∀ i, Subalgebra (C.D i).toSubring B
  p : ∀ i, S i
  inv : ∀ i, (p i : B) * σ (C.q i) = 1
  points : ∀ i, ∀ I : Ideal B, I.IsMaximal → ∃ M : Ideal (S i), M ≠ ⊤ ∧ p i ∈ M ∧
    ∀ z : S i, (z : B) ∈ I → z ∈ M

omit [Algebra K B] [IsScalarTower k K B] in
theorem on_component (H : Subalgebra k B) (x : H) (t : K) (ht : Transcendental k t)
    (φ : K →ₐ[k] B) (e : x.val = φ t) (I : Ideal B) (hi : I.IsMaximal)
    (p : k[X]) (hp : p ≠ 0) : aeval x p ∉ I.comap H.val :=
  have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hp
  have he : H.val (aeval x p) = φ (aeval t p) :=
    (aeval_algHom_apply H.val x p).symm.trans
      ((congrArg (fun z ↦ aeval z p) e).trans (aeval_algHom_apply φ t p))
  fun h ↦ hi.ne_top (I.eq_top_of_isUnit_mem (show H.val (aeval x p) ∈ I from h)
    (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map φ))

theorem choose_marks [IsArtinianRing B] (H : Subalgebra k B) (hH : H.FG)
    (x y : H) (t : K) (ht : Transcendental k t) (σ : K →ₐ[k] B)
    (ex : x.val = algebraMap K B t) (ey : y.val = σ t) :
    ∃ p : Mark → k[X], (∀ i, p i ≠ 0) ∧
      ∀ i, ∀ I : Ideal B, I.IsMaximal → ∃ f : H →ₐ[k] Closure k,
        (∀ a : H, a.val ∈ I → f a = 0) ∧ f (aeval y (p i)) = 0 ∧
        ∀ l, l ≠ i → f (aeval x (p l)) ≠ 0 :=
  let J := {I : Ideal B // I.IsMaximal}
  haveI : Algebra.FiniteType k H := H.fg_iff_finiteType.mp hH
  letI : Fintype J := (IsArtinianRing.setOfPred_isMaximal_finite B).fintype
  let P := fun j : J ↦ j.val.comap H.val
  haveI : ∀ j, (P j).IsPrime := fun j ↦
    haveI := j.property.isPrime
    Ideal.comap_isPrime H.val j.val
  let e := Fintype.equivFin Mark
  let ⟨p,hp,hw⟩ := point_polynomials x y P
    (fun j ↦ on_component H x t ht (IsScalarTower.toAlgHom k K B) ex _ j.property)
    (fun j ↦ on_component H y t ht σ ey _ j.property) (Fintype.card Mark) ∅ Set.finite_empty
  ⟨p ∘ e,fun i ↦ (hp (e i)).1,fun i I hi ↦
    let ⟨f,hf,hg,_,hl⟩ := hw (e i) ⟨I,hi⟩
    ⟨f,hf,(aeval_algHom_apply f y _).symm.trans hg,fun l h ne ↦
      hl (e l) (fun he ↦ h (e.injective he)) ((aeval_algHom_apply f x _).trans ne)⟩⟩

theorem prepare [IsArtinianRing B] (t : K) (ht : Transcendental k t) (σ : K →ₐ[k] B)
    (T : Subalgebra k K) (fg : T.FG) (htT : t ∈ T) :
    Nonempty (Prepared k K B t σ T) :=
  let φ := IsScalarTower.toAlgHom k K B
  let ⟨s,hs,he⟩ := Subalgebra.fg_def.mp fg
  let H := Algebra.adjoin k (insert (σ t) (φ '' s))
  have hH : H.FG := Subalgebra.fg_def.mpr ⟨_,(hs.image φ).insert _,rfl⟩
  have base : T ≤ H.comap φ := he ▸ Algebra.adjoin_le
    (fun _ ha ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_image_of_mem φ ha)))
  let x : H := ⟨φ t,base htT⟩
  let y : H := ⟨σ t,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let ⟨p,hp,hw⟩ := choose_marks H hH x y t ht σ rfl rfl
  let q := fun i ↦ (aeval t (p i))⁻¹
  have unit : ∀ i, aeval t (p i) * q i = 1 := fun i ↦
    mul_inv_cancel₀ ((map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr (hp i))
  let D := fun i ↦ Algebra.adjoin k (s ∪ q '' {j | i ≠ j})
  have hb : ∀ i, T ≤ D i := fun _ ↦ he ▸ Algebra.adjoin_mono Set.subset_union_left
  let C : Chart k K (Fin 5) := {
    R := ⨅ i, D i
    t := t
    ht := Algebra.mem_iInf.mpr fun i ↦ hb i htT
    q := q
    D := D
    base := iInf_le _
    other := fun _ j h ↦ Algebra.subset_adjoin (Set.mem_union_right _ ⟨j,h,rfl⟩)
    inter := fun _ ↦ Algebra.mem_iInf.mpr }
  let V := fun i ↦ H ⊔ (D i).map φ
  let S := fun i ↦ (⟨(V i).toSubsemiring, fun r ↦
    (show (D i).map φ ≤ V i from le_sup_right) (Subalgebra.mem_map.mpr
      ⟨r.val,r.property,rfl⟩)⟩ : Subalgebra (D i).toSubring B)
  let a := fun i ↦ aeval y (p i)
  let b := fun i ↦ (⟨(a i).val,(show H ≤ V i from le_sup_left) (a i).property⟩ : S i)
  have val : ∀ i, (b i).val * σ (q i) = 1 := fun i ↦
    have eb : (b i).val = σ (aeval t (p i)) :=
      (aeval_algHom_apply H.val y (p i)).symm.trans (aeval_algHom_apply σ t _)
    (congrArg (· * σ (q i)) eb).trans ((map_mul σ _ _).symm.trans
      ((congrArg σ (unit i)).trans (map_one σ)))
  ⟨C,rfl,fun _ h ↦ Algebra.mem_iInf.mpr fun i ↦ hb i h,
    fun i ↦ Subalgebra.fg_def.mpr ⟨_,hs.union ((Set.toFinite {j | i ≠ j}).image q),rfl⟩,
    S,b,val,fun i I hi ↦
      let ⟨f,hf,hz,hg⟩ := hw i I hi
      have hd : D i ≤ (clearAt f).comap φ := Algebra.adjoin_le fun _ h ↦
        h.elim (fun h' ↦ clearAt_base f (base (he ▸ Algebra.subset_adjoin h')))
          (fun ⟨j,hj,eq⟩ ↦
            have ea : (aeval x (p j)).val = φ (aeval t (p j)) :=
              (aeval_algHom_apply H.val x (p j)).symm.trans (aeval_algHom_apply φ t _)
            have ei : (aeval x (p j)).val * φ (q j) = 1 :=
              (congrArg (· * φ (q j)) ea).trans ((map_mul φ _ _).symm.trans
                ((congrArg φ (unit j)).trans (map_one φ)))
            eq ▸ (show q j ∈ (clearAt f).comap φ from
              clearAt_inv f (hg j (Ne.symm hj)) _ ei))
      have hv : V i ≤ clearAt f := sup_le (clearAt_base f) (Subalgebra.map_le.mpr hd)
      proper_point f (S i) (fun z ↦ hv z.property) I hf (b i) (a i) rfl hz⟩


namespace Prepared

variable {t : K} {σ : K →ₐ[k] B} {T : Subalgebra k K} {d : ℕ}
  (w : Prepared k K B t σ T) (ε : B →ₐ[K] K) (diag : ∀ a, ε (σ a) = a)
  (gen : Algebra.adjoin K ({σ t} : Set B) = ⊤)
  (b : Module.Basis (Fin (d+1)) K B) (pow : ∀ i, b i = σ t ^ i.val)

def curve : Curve w.C B (Fin (d+1)) where
  σ := σ
  ε := ε
  diag := diag
  gen := w.same.symm ▸ gen
  basis := b
  v := fun j ↦ w.C.t ^ j.val
  reg := fun _ ↦ w.C.R.pow_mem w.C.ht _
  rep := fun j ↦ (map_pow σ w.C.t j.val).trans
    ((congrArg (fun a ↦ σ a ^ j.val) w.same).trans (pow j).symm)
  noeth := fun i ↦ isNoetherianRing_of_fg (w.fg i)
  S := w.S
  p := w.p
  inv := w.inv
  points := w.points

theorem power : PowerBasis (w.curve ε diag gen b pow) :=
  fun i ↦ (pow i).trans (congrArg (fun a ↦ σ a ^ i.val) w.same.symm)

end Prepared
end LiftingProblem.BT3.Marked
