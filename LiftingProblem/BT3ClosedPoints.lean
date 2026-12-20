module

public import LiftingProblem.BT3MarkedRank
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Artinian.Ring

/-! # Specializing each component separately for BT3, I3–4

The polynomial attached to a mark need not be irreducible. Multiply the
minimal polynomials of the second coordinates, one point per component.
Only specialization on a finitely generated algebra is used. -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked
open Polynomial Set
universe u
variable {k H : Type u} [Field k] [CommRing H] [Algebra k H]

abbrev Closure (k : Type u) [Field k] := AlgebraicClosure k

theorem specialize [Algebra.FiniteType k H] (I : Ideal H) [I.IsPrime]
    (z : H) (hz : z ∉ I) :
    ∃ f : H →ₐ[k] Closure k, (∀ a ∈ I, f a = 0) ∧ f z ≠ 0 :=
  have hj : I.jacobson = I :=
    (isJacobsonRing_of_finiteType (A := k) (B := H)).out (Ideal.IsPrime.isRadical inferInstance)
  have ex : ∃ J : Ideal H, I ≤ J ∧ J.IsMaximal ∧ z ∉ J :=
    Classical.byContradiction fun h ↦ hz (hj ▸ (show z ∈ I.jacobson from
      Ideal.mem_sInf.mpr fun J e ↦ Classical.byContradiction fun hn ↦ h ⟨J,e.1,e.2,hn⟩))
  let ⟨J,le,_hm,hn⟩ := ex
  letI := Ideal.Quotient.field J
  haveI := finite_of_finite_type_of_isJacobsonRing k (H ⧸ J)
  let g : (H ⧸ J) →ₐ[k] Closure k := IsAlgClosed.lift
  let f := g.comp (Ideal.Quotient.mkₐ k J)
  have ker : RingHom.ker f = J :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mkₐ k J).toRingHom
      g.toRingHom.injective).trans (Ideal.Quotient.mkₐ_ker k J)
  ⟨f,fun _ ha ↦ RingHom.mem_ker.mp (ker.symm ▸ le ha),
    fun e ↦ hn (ker ▸ RingHom.mem_ker.mpr e)⟩

theorem avoid_both [Algebra.FiniteType k H] (x y : H) (I : Ideal H) [I.IsPrime]
    (hx : ∀ p : k[X], p ≠ 0 → aeval x p ∉ I)
    (hy : ∀ p : k[X], p ≠ 0 → aeval y p ∉ I)
    (U : Set (Closure k)) (hU : U.Finite) :
    ∃ f : H →ₐ[k] Closure k, (∀ a ∈ I, f a = 0) ∧ f x ∉ U ∧
      ∀ a ∈ U, aeval (f y) (minpoly k a) ≠ 0 :=
  letI : Fintype U := hU.fintype
  let p := ∏ a : U, minpoly k a.val
  have hn : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral a.val)
  have hv : aeval x p * aeval y p ∉ I := fun h ↦
    ((Ideal.IsPrime.mul_mem_iff_mem_or_mem (inferInstance : I.IsPrime)).mp h).elim
      (hx p hn) (hy p hn)
  let ⟨f,hf,he⟩ := specialize (k := k) I _ hv
  have eq : aeval (f x) p * aeval (f y) p ≠ 0 := by
    rwa [aeval_algHom_apply, aeval_algHom_apply, ← map_mul]
  have nz : ∀ a ∈ U, ∀ v : Closure k, aeval v p ≠ 0 → aeval v (minpoly k a) ≠ 0 :=
    fun a ha v h e ↦ h (aeval_eq_zero_of_dvd_aeval_eq_zero
      (Finset.dvd_prod_of_mem (fun b : U ↦ minpoly k b.val) (Finset.mem_univ ⟨a,ha⟩)) e)
  have nn := mul_ne_zero_iff.mp eq
  ⟨f,hf, fun h ↦ nz _ h _ nn.1 (minpoly.aeval _ _),fun a ha ↦ nz a ha _ nn.2⟩

variable {J : Type u} [Fintype J] [Algebra.FiniteType k H]

theorem point_polynomials (x y : H) (I : J → Ideal H) [∀ j, (I j).IsPrime]
    (hx : ∀ j, ∀ p : k[X], p ≠ 0 → aeval x p ∉ I j)
    (hy : ∀ j, ∀ p : k[X], p ≠ 0 → aeval y p ∉ I j)
    (n : ℕ) (U : Set (Closure k)) (hU : U.Finite) :
    ∃ p : Fin n → k[X], (∀ i, p i ≠ 0 ∧ ∀ a ∈ U, aeval a (p i) ≠ 0) ∧
      ∀ i j, ∃ f : H →ₐ[k] Closure k, (∀ a ∈ I j, f a = 0) ∧
        aeval (f y) (p i) = 0 ∧ f x ∉ U ∧ ∀ l, l ≠ i → aeval (f x) (p l) ≠ 0 :=
  match n with
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n+1 =>
    let ex := fun j ↦ avoid_both x y (I j) (hx j) (hy j) U hU
    let f := fun j ↦ (ex j).choose
    let spec := fun j ↦ (ex j).choose_spec
    let q := ∏ j, minpoly k (f j y)
    have hn : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      minpoly.ne_zero (Algebra.IsIntegral.isIntegral (f j y))
    have hz : ∀ j, aeval (f j y) q = 0 := fun j ↦ aeval_eq_zero_of_dvd_aeval_eq_zero
      (Finset.dvd_prod_of_mem (fun i ↦ minpoly k (f i y)) (Finset.mem_univ j)) (minpoly.aeval k _)
    have hq : ∀ a ∈ U, aeval a q ≠ 0 := fun a ha ↦
      have nz : ∀ j, aeval a (minpoly k (f j y)) ≠ 0 := fun j e ↦
        have hm := Algebra.IsIntegral.isIntegral (R := k) (f j y)
        have eq := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hm) e (minpoly.monic hm)
        (spec j).2.2 a ha (eq ▸ minpoly.aeval k (f j y))
      (map_prod (aeval a) (fun j ↦ minpoly k (f j y)) Finset.univ).symm ▸
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ nz j
    let V := (U ∪ {a : Closure k | aeval a q = 0}) ∪ Set.range (fun j ↦ f j x)
    have hr : {a : Closure k | aeval a q = 0}.Finite :=
      (q.aroots (Closure k)).finite_toSet.subset fun _ h ↦ mem_aroots.mpr ⟨hn,h⟩
    have hv : V.Finite := (hU.union hr).union (finite_range _)
    let ⟨p,hp,he⟩ := point_polynomials x y I hx hy n V hv
    ⟨Fin.cons q p,Fin.cases ⟨hn,hq⟩
        (fun i ↦ ⟨(hp i).1,fun a ha ↦ (hp i).2 a (.inl (.inl ha))⟩),
      Fin.cases (fun j ↦ ⟨f j,(spec j).1,hz j,(spec j).2.1,
        Fin.cases (fun h ↦ (h rfl).elim) (fun l _ ↦ (hp l).2 _ (.inr ⟨j,rfl⟩))⟩)
        (fun i j ↦
          let ⟨g,hg,gy,gx,gl⟩ := he i j
          ⟨g,hg,gy,fun h ↦ gx (.inl (.inl h)),
            Fin.cases (fun _ h ↦ gx (.inl (.inr h))) (fun l h ↦
              gl l fun e ↦ h (congrArg Fin.succ e))⟩)⟩

end LiftingProblem.BT3.Marked
