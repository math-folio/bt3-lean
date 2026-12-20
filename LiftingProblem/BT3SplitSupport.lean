module

public import LiftingProblem.BT3DoubleCotangent
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-! # Detecting a one-generator action on a finite indecomposable -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Split
open LinearMap Module
universe u
variable {k A X : Type u} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup X] [Module A X]

theorem fitting [IsArtinian A X] [IsNoetherian A X] (h : Indecomposable A X)
    (T : Module.End A X) : Function.Injective T ∨ IsNilpotent T :=
  or_iff_not_imp_left.mpr fun hn ↦
    let ⟨n,hc,hp⟩ := (T.eventually_isCompl_ker_pow_range_pow.and
      (Filter.eventually_ge_atTop 1)).exists
    have hker : ker (T ^ n) ≠ ⊥ := fun he ↦ hn fun x y hxy ↦
      (ker_eq_bot.mp he) (by rw [← Nat.sub_add_cancel hp, pow_succ, mul_apply_eq_comp,
        mul_apply_eq_comp, hxy])
    ⟨n, range_eq_bot.mp ((h.2 _ _ hc).resolve_left hker)⟩

theorem support [IsArtinianRing A] [IsNoetherianRing A] [IsArtinian A X]
    [IsNoetherian A X] (h : Indecomposable A X) :
    ∃ I : Ideal A, I.IsMaximal ∧ ∃ n : ℕ, I^n ≤ Module.annihilator A X :=
  haveI := h.1
  let ⟨I,hi⟩ := associatedPrimes.nonempty A X
  haveI := IsAssociatedPrime.isPrime hi
  have hr : I ≤ (Module.annihilator A X).radical := fun a ha ↦
    let ⟨_x,hx,hz⟩ := (biUnion_associatedPrimes_eq_zero_divisors A X) ▸
      (show a ∈ ⋃ p ∈ associatedPrimes A X, (p : Set A) from Set.mem_iUnion₂.mpr ⟨I,hi,ha⟩)
    let T := Module.toModuleEnd A (S := A) X
    have hn : ¬ Function.Injective (T a) := fun e ↦ hx (e (hz.trans (map_zero _).symm))
    let ⟨n,he⟩ := (fitting h (T a)).resolve_left hn
    ⟨n, Module.mem_annihilator.mpr fun y ↦ LinearMap.congr_fun ((map_pow T a n).trans he) y⟩
  let ⟨n,hn⟩ := (Module.annihilator A X).exists_radical_pow_le_of_fg
    (Ideal.fg_of_isNoetherianRing _)
  ⟨I,IsArtinianRing.isMaximal_of_isPrime I,n,(Ideal.pow_right_mono hr n).trans hn⟩

theorem cotangent_generator [Module.Finite k A] (I : Ideal A)
    (hd : finrank k I.Cotangent ≤ 1) :
    ∃ t ∈ I, I ≤ Ideal.span {t} ⊔ I^2 :=
  haveI : Module.Finite k I.Cotangent :=
    Module.Finite.of_surjective (I.toCotangent.restrictScalars k) I.toCotangent_surjective
  let ⟨w,hw⟩ := (Submodule.isPrincipal_iff _).mp (finrank_le_one_iff_top_isPrincipal.mp hd)
  let ⟨t,ht⟩ := I.toCotangent_surjective w
  ⟨t,t.property,fun x hx ↦
    let z : I := ⟨x,hx⟩
    let ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show I.toCotangent z ∈ Submodule.span k {w} from hw ▸ Submodule.mem_top)
    have hz : x - (a • t : I).val ∈ I^2 := I.toCotangent_eq.mp
      (ha.symm.trans ((congrArg (a • ·) ht.symm).trans
        (LinearMap.map_smul_of_tower _ _ _).symm))
    Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_left _ (algebraMap k A a)
      (Ideal.subset_span (Set.mem_singleton t.val)), _, hz, by
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, add_sub_cancel]⟩⟩

theorem lift_generator (I : Ideal A) (t : A)
    (h : I ≤ Ideal.span {t} ⊔ I^2) (n : ℕ) :
    I ≤ Ideal.span {t} ⊔ I^n :=
  Nat.rec (by simp [Ideal.one_eq_top]) (fun n ih ↦
    have e : I^2 ≤ Ideal.span {t} ⊔ I^(n+1) := by
      rw [pow_two, pow_succ']
      exact (Ideal.mul_mono le_rfl ih).trans (by
        rw [Ideal.mul_sup]; exact sup_le_sup_right Ideal.mul_le_right _)
    h.trans (sup_le le_sup_left e)) n

theorem approximate (ε : A →ₐ[k] k) (t : A) (ht : t ∈ RingHom.ker ε)
    (h : RingHom.ker ε ≤ Ideal.span {t} ⊔ (RingHom.ker ε)^2) (n : ℕ) :
    ∀ a : A, ∃ b ∈ Algebra.adjoin k ({t} : Set A), a - b ∈ (RingHom.ker ε)^n :=
  let I := RingHom.ker ε
  let S := Algebra.adjoin k ({t} : Set A)
  Nat.rec (motive := fun m ↦ ∀ a : A, ∃ b ∈ S, a - b ∈ I^m)
    (fun _ ↦ ⟨0,S.zero_mem, by simp [Ideal.one_eq_top]⟩)
    (fun m ih a ↦
      let c := algebraMap k A (ε a)
      have hc : a - c ∈ I := (Triple.center ε a).property
      let ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (lift_generator I t h (m+1) hc)
      let ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hu
      let ⟨s,hs,hs'⟩ := ih r
      have hm : t * (r-s) ∈ I^(m+1) := (pow_succ' I m).symm ▸ Ideal.mul_mem_mul ht hs'
      have eq : a - (c + t*s) = v + t*(r-s) := by
        rw [← sub_sub, ← he, hr, mul_sub]
        abel
      ⟨c+t*s,S.add_mem (S.algebraMap_mem _) (S.mul_mem (Algebra.subset_adjoin
        (Set.mem_singleton _)) hs), eq.symm ▸ (I^(m+1)).add_mem hv hm⟩) n

theorem stable_bound [IsArtinianRing A] (I : Ideal A) :
    ∃ n : ℕ, ∀ m : ℕ, I^n ≤ I^m :=
  let f : ℕ →o (Submodule A A)ᵒᵈ := ⟨fun m ↦ OrderDual.toDual (I^m),
    fun _ _ h ↦ Ideal.pow_le_pow_right h⟩
  let ⟨n,hn⟩ := IsArtinian.monotone_stabilizes f
  ⟨n,fun m ↦ (le_total n m).elim (fun h ↦ le_of_eq (congrArg OrderDual.ofDual (hn m h)))
    Ideal.pow_le_pow_right⟩

end LiftingProblem.BT3.Split
