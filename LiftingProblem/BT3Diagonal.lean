module

public import LiftingProblem.BT3MarkedRank
public import LiftingProblem.BT3Primes
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Adjoin.FG

/-! # Realizing the diagonal curve y = x over an arbitrary field -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked

open Polynomial Module
universe u
variable {k : Type u} [Field k]

abbrev Label := Option (Index (Fin 5))

structure Primes (k : Type u) [Field k] where
  p : Label → k[X]
  inj : Function.Injective p
  mon : ∀ i, (p i).Monic
  irr : ∀ i, Irreducible (p i)

theorem exists_primes (k : Type u) [Field k] : Nonempty (Primes k) :=
  let e := Fintype.equivFin Label
  let ⟨p,hi,hp,_⟩ := choose_primes (k := k) (fun (_ : Empty) (_ _ : AlgebraicClosure k) ↦ False)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (Fintype.card Label) ∅ Set.finite_empty
  ⟨p ∘ e, hi.comp e.injective, fun i ↦ (hp (e i)).1, fun i ↦ (hp (e i)).2.1⟩

theorem poly_mem (p : k[X]) : algebraMap k[X] (RatFunc k) p ∈
    Algebra.adjoin k ({RatFunc.X} : Set (RatFunc k)) :=
  by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p,RatFunc.aeval_X_left_eq_algebraMap p⟩

theorem fractions_X (k : Type u) [Field k] : Fractions k (RatFunc.X : RatFunc k) :=
  fun a ↦
    have hn := (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr a.denom_ne_zero
    ⟨_, poly_mem a.denom, hn, (mul_comm _ a).symm ▸
      (div_eq_iff hn).mp a.num_div_denom ▸ poly_mem a.num⟩

namespace Primes
variable (r : Primes k)

def val (i : Label) := algebraMap k[X] (RatFunc k) (r.p i)
def q (i : Label) := (r.val i)⁻¹
def gens (i : Label) := insert (RatFunc.X : RatFunc k) (r.q '' {j | i ≠ j})
def D (i : Label) := Algebra.adjoin k (r.gens i)

theorem fg (i : Label) : (r.D i).FG :=
  Subalgebra.fg_def.mpr ⟨_, ((Set.toFinite _).image r.q).insert RatFunc.X, rfl⟩

def chart : Chart k (RatFunc k) (Fin 5) where
  R := ⨅ i, r.D i
  t := RatFunc.X
  ht := Algebra.mem_iInf.mpr fun _ ↦ Algebra.subset_adjoin (Set.mem_insert _ _)
  q := r.q
  D := r.D
  base := iInf_le _
  other := fun _ j h ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j,h,rfl⟩)
  inter := fun _ ↦ Algebra.mem_iInf.mpr

theorem val_ne (i : Label) : r.val i ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr (r.irr i).ne_zero

theorem avoid (i : Label) (x : RatFunc k) (hx : x ∈ r.D i) : ¬ r.p i ∣ x.denom :=
  have no : ¬ r.p i ∣ 1 := fun h ↦ (r.irr i).not_isUnit (isUnit_of_dvd_one h)
  have step : ∀ a b : RatFunc k, ¬ r.p i ∣ a.denom → ¬ r.p i ∣ b.denom →
      ¬ r.p i ∣ a.denom * b.denom := fun _ _ ha hb h ↦
    ((r.irr i).prime.dvd_or_dvd h).elim ha hb
  Algebra.adjoin_induction (s := r.gens i) (p := fun a _ ↦ ¬ r.p i ∣ a.denom)
    (fun _ h ↦ h.elim
      (fun eq ↦ by rw [eq, RatFunc.denom_X]; exact no)
      (fun ⟨j,hj,eq⟩ hd ↦
        have dvd : r.p i ∣ r.p j := by
          rw [← eq] at hd
          simpa only [val, RatFunc.num_algebraMap] using hd.trans (RatFunc.denom_inv_dvd (r.val j))
        hj (r.inj (eq_of_monic_of_associated (r.mon i) (r.mon j)
          ((r.irr i).associated_of_dvd (r.irr j) dvd)))))
    (fun _ ↦ by rw [RatFunc.algebraMap_eq_C, RatFunc.denom_C]; exact no)
    (fun a b _ _ ha hb hd ↦ step a b ha hb (hd.trans (RatFunc.denom_add_dvd a b)))
    (fun a b _ _ ha hb hd ↦ step a b ha hb (hd.trans (RatFunc.denom_mul_dvd a b))) hx

theorem missing (i : Label) : r.q i ∉ r.D i :=
  fun h ↦ r.avoid i _ h (by
    simpa only [q, val, RatFunc.num_algebraMap] using
      (RatFunc.associated_denom_inv (r.val_ne i)).symm.dvd)

def S (i : Label) : Subalgebra (r.D i).toSubring (RatFunc k) :=
  ⟨(r.D i).toSubsemiring,fun a ↦ a.property⟩

def primeElem (i : Label) : r.S i :=
  ⟨r.val i, Algebra.adjoin_le (S := r.D i)
    (Set.singleton_subset_iff.mpr (r.chart.base i r.chart.ht)) (poly_mem (r.p i))⟩

theorem proper (i : Label) : Ideal.span {r.primeElem i} ≠ ⊤ :=
  fun e ↦
    let ⟨b,hb⟩ := (Ideal.span_singleton_eq_top.mp e).exists_right_inv
    have he : r.val i * b.val = 1 := congrArg Subtype.val hb
    have eq : b.val = r.q i := eq_inv_of_mul_eq_one_right he
    r.missing i (eq ▸ (show b.val ∈ r.D i from b.property))

def curve : Curve r.chart (RatFunc k) (Fin 1) where
  σ := AlgHom.id _ _
  ε := AlgHom.id _ _
  diag := fun _ ↦ rfl
  gen := top_unique fun a _ ↦ Subalgebra.algebraMap_mem _ a
  basis := Basis.singleton _ _
  v := fun _ ↦ 1
  reg := fun _ ↦ r.chart.R.one_mem
  rep := fun j ↦ (Basis.singleton_apply _ _ j).symm
  noeth := fun i ↦ isNoetherianRing_of_fg (r.fg i)
  S := r.S
  p := r.primeElem
  inv := fun i ↦ mul_inv_cancel₀ (r.val_ne i)
  points := fun i I hI ↦
    haveI := hI.isPrime
    ⟨_, r.proper i, Ideal.subset_span (Set.mem_singleton _), fun z hz ↦
      have he : z = 0 := Subtype.ext (show z.val ∈ (⊥ : Ideal (RatFunc k)) from
        I.eq_bot_of_prime ▸ hz)
      he.symm ▸ Ideal.zero_mem _⟩

theorem power : PowerBasis r.curve :=
  fun i ↦ (Basis.singleton_apply (Fin 1) _ i).trans (by rw [show i.val = 0 from Fin.val_eq_zero i, pow_zero])

variable {ι L : Type u} [AddCommGroup L] [Module k L]
  {P : Fin 5 → Submodule k L} {b : Basis ι k L} {f g : ι → k}

theorem rec_of_commute (m : space r.chart P b f →ₗ[k] space r.chart P b g)
    (h : ∀ v, m (shiftOp r.chart P b f v) = shiftOp r.chart P b g (m v)) :
    recurrence r.curve m :=
  have hc : coeff r.curve 0 = r.chart.t := by
    simp only [coeff, curve, Basis.equivFun_apply, Basis.singleton_repr, Nat.zero_add, pow_one, AlgHom.id_apply]
  fun v ↦ by
    rw [Fin.sum_univ_one, hc, Fin.val_zero, pow_zero, pow_one, h]
    rfl


theorem intertwiner [Nonempty ι] (hp : ScalarRigid P)
    (m : space r.chart P b f →ₗ[k] space r.chart P b g)
    (h : ∀ v, m (shiftOp r.chart P b f v) = shiftOp r.chart P b g (m v)) :
    m = 0 ∨ (f = g ∧ Function.Injective m) :=
  let ⟨cross, c, hc⟩ := action_of_recurrence r.curve r.power (fractions_X k) hp m
    (r.rec_of_commute m h)
  or_iff_not_imp_left.mpr fun hn ↦
    have nz : c.val ≠ 0 := fun he ↦ hn (LinearMap.ext fun x ↦ Subtype.ext (by
      rw [hc, he, zero_smul]; rfl))
    ⟨Classical.byContradiction fun ne ↦ hn (cross ne), fun x y eq ↦
      Subtype.ext (smul_right_injective _ nz ((hc x).symm.trans
        ((congrArg Subtype.val eq).trans (hc y))))⟩

end Primes
end LiftingProblem.BT3.Marked
