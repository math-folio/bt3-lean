module

public import LiftingProblem.BT3MixedPolynomial

/-! # Polynomial relations on the maps of marked modules -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked
open Polynomial Module LinearMap TensorProduct
universe u
variable {k K V H : Type u} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [AddCommGroup H] [Module k H] [Module K H] [IsScalarTower k K H]

/-- y acts by precomposition and the coefficients in K by postcomposition. -/
def operator (T : Module.End k V) (P : K[X]) : Module.End K (V →ₗ[k] H) :=
  aeval (LinearMap.lcomp K H T) P

theorem divides {T : Module.End k V} {P Q : K[X]} {m : V →ₗ[k] H}
    (hd : P ∣ Q) (h : operator T P m = 0) : operator T Q m = 0 :=
  let ⟨a,e⟩ := hd
  by rw [e,mul_comm,operator,map_mul,mul_apply_eq_comp,show aeval (lcomp K H T) P m = 0 from h,
    map_zero]

theorem op_pow (T : Module.End k V) (m : V →ₗ[k] H) (n : ℕ) (v : V) :
    ((lcomp K H T ^ n) m) v = m ((T ^ n) v) :=
  Nat.rec (motive := fun i ↦ ∀ v, ((lcomp K H T ^ i) m) v = m ((T ^ i) v))
    (fun _ ↦ by rw [pow_zero,pow_zero]; rfl)
    (fun i ih w ↦ by rw [pow_succ' (lcomp K H T),pow_succ T,mul_apply_eq_comp,
      mul_apply_eq_comp]; exact ih (T w)) n v

theorem op_map (T : Module.End k V) (m : V →ₗ[k] H) (a : k[X]) :
    operator T (a.map (algebraMap k K)) m = m.comp (aeval T a) := LinearMap.ext fun v ↦ by
  simp only [operator,aeval_eq_sum_range,natDegree_map,coeff_map,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,op_pow,map_sum,map_smul,IsScalarTower.algebraMap_smul]

theorem cancel_pure {T : Module.End k V} {P Q : K[X]} {m : V →ₗ[k] H}
    {a : k[X]} (hd : P ∣ Q * a.map (algebraMap k K))
    (hs : Function.Surjective (aeval T a)) (h : operator T P m = 0) :
    operator T Q m = 0 :=
  have he : (operator T Q m).comp (aeval T a) = 0 :=
    have h' := divides hd h
    by rwa [mul_comm,operator,map_mul,mul_apply_eq_comp,
      show aeval (lcomp K H T) Q = operator T Q from rfl,
      ← show operator T (a.map (algebraMap k K)) = aeval (lcomp K H T) _ from rfl, op_map] at h'
  LinearMap.ext fun v ↦ (hs v).elim fun w hw ↦ hw ▸ LinearMap.congr_fun he w

theorem eval_relation (T : Module.End k V) (m : V →ₗ[k] H)
    (d : ℕ) (c : Fin (d+1) → K)
    (he : operator T (X^(d+1) - ∑ i, Polynomial.C (c i) * X^i.val) m = 0) (v : V) :
    m ((T ^ (d+1)) v) = ∑ i, c i • m ((T ^ i.val) v) := by
  simpa only [operator,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,
    ← Algebra.smul_def,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    op_pow,LinearMap.zero_apply,sub_eq_zero] using LinearMap.congr_fun he v

variable {L ι : Type u} [AddCommGroup L] [Module k L] {C : Chart k K (Fin 5)}
  {P : Fin 5 → Submodule k L} {b : Basis ι k L} {f g : ι → k}

def Killed (p : K[X]) (m : space C P b f →ₗ[k] space C P b g) : Prop :=
  operator (k := k) (V := ↥(space C P b f)) (H := K ⊗[k] (L × L)) (shiftOp C P b f) p ((space C P b g).subtype.comp m) = 0

theorem abstract_recurrence {p : K[X]} {d : ℕ}
    (E : Curve C (AdjoinRoot p) (Fin (d+1))) (hp : PowerBasis E)
    (hr : E.σ C.t = AdjoinRoot.root p)
    (T : Module.End k V) (m : V →ₗ[k] H) (hm : operator T p m = 0) :
    ∀ v, m ((T ^ (d+1)) v) = ∑ i, coeff E i • m ((T ^ i.val) v) :=
  let z := E.σ C.t
  let q : K[X] := X^(d+1) - ∑ i : Fin (d+1), Polynomial.C (coeff E i) * X^i.val
  have hz : aeval z q = 0 :=
    have he : (∑ i, coeff E i • z ^ i.val) = z ^ (d+1) :=
      (Finset.sum_congr rfl (fun i _ ↦ congrArg (coeff E i • ·) (hp i).symm)).trans
        (E.basis.sum_equivFun _)
    by simpa only [q,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,
      ← Algebra.smul_def,sub_eq_zero] using he.symm
  have hd : p ∣ q := AdjoinRoot.mk_eq_zero.mp
    ((AdjoinRoot.aeval_eq q).symm.trans ((congrArg (fun a ↦ aeval a q) hr.symm).trans hz))
  eval_relation T m d (coeff E) (divides hd hm)

theorem recurrence_of_killed {p : K[X]} {d : ℕ}
    (E : Curve C (AdjoinRoot p) (Fin (d+1))) (hp : PowerBasis E)
    (hr : E.σ C.t = AdjoinRoot.root p)
    (m : space C P b f →ₗ[k] space C P b g) (hm : Killed p m) :
    recurrence E m :=
  by
    have h := abstract_recurrence (V := ↥(space C P b f)) (H := K ⊗[k] (L × L)) E hp hr
      (shiftOp C P b f) ((space C P b g).subtype.comp m)
    exact h hm

theorem shift_surjective (a : k[X]) (ha : aeval C.t a ≠ 0)
    (hi : (aeval C.t a)⁻¹ ∈ C.R) :
    Function.Surjective (aeval (shiftOp C P b f) a) :=
  let t : C.R := ⟨C.t,C.ht⟩
  let s : C.R := ⟨_,hi⟩
  have unit : aeval t a * s = 1 :=
    Subtype.ext (show C.R.val (aeval t a) * s.val = 1 from
      (congrArg (· * s.val) (aeval_algHom_apply C.R.val t a).symm).trans (mul_inv_cancel₀ ha))
  let ρ := action C P b f
  have e : aeval (shiftOp C P b f) a * ρ s = 1 :=
    (congrArg (· * ρ s) (aeval_algHom_apply ρ t a)).trans
      ((map_mul ρ _ _).symm.trans ((congrArg ρ unit).trans (map_one ρ)))
  fun v ↦ ⟨ρ s v, LinearMap.congr_fun e v⟩

theorem remove_on_space {p q : K[X]} {a : k[X]}
    (hd : p ∣ q * a.map (algebraMap k K)) (ha : aeval C.t a ≠ 0)
    (hi : (aeval C.t a)⁻¹ ∈ C.R)
    (m : space C P b f →ₗ[k] space C P b g) (h : Killed p m) : Killed q m :=
  by
    have e := cancel_pure (k := k) (V := ↥(space C P b f)) (H := K ⊗[k] (L × L))
      (m := (space C P b g).subtype.comp m) (T := shiftOp C P b f)
      hd (shift_surjective a ha hi)
    exact e h

/-- An arbitrary coefficient field and a polynomial acting on lower entries.
The chart may include any prescribed finite list of rational functions. -/
theorem polynomial_family (p : (RatFunc k)[X]) (hn : p ≠ 0)
    (hd : aeval (RatFunc.X : RatFunc k) p = 0)
    (s : Set (RatFunc k)) (hs : s.Finite) :
    ∃ C : Chart k (RatFunc k) (Fin 5), C.t = RatFunc.X ∧ s ⊆ C.R ∧ (C.D none).FG ∧
      ∀ {L ι : Type u} [AddCommGroup L] [Module k L] [Nonempty ι]
        {P : Fin 5 → Submodule k L} {b : Basis ι k L} {f g : ι → k},
        ScalarRigid P → ∀ m : space C P b f →ₗ[k] space C P b g, Killed p m →
          (f ≠ g → m = 0) ∧ ∃ c : C.R, ∀ v, (m v).val = c.val • v.val :=
  let t := (RatFunc.X : RatFunc k)
  let ⟨q,hq,hdiag,mix,a,ha,dvd⟩ := remove_pure _ RatFunc.transcendental_X p hn hd
  let z := (aeval t a)⁻¹
  let S := insert t (insert z s)
  let T := Algebra.adjoin k S
  have fg : T.FG := Subalgebra.fg_def.mpr ⟨_,(hs.insert z).insert t,rfl⟩
  let ⟨_,C,E,eq,inc,hfg,hb,hr⟩ := mixed_curve mix hq hdiag T fg
    (Algebra.subset_adjoin (Set.mem_insert _ _))
  have nz : aeval C.t a ≠ 0 := by
    rw [eq]
    exact (map_ne_zero_iff _ (transcendental_iff_injective.mp RatFunc.transcendental_X)).mpr ha
  have hi : (aeval C.t a)⁻¹ ∈ C.R := by
    rw [eq]
    exact inc (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hf : Fractions k C.t := eq.symm ▸ fractions_X k
  ⟨C,eq,fun _ h ↦ inc (Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ h))),hfg,fun {_ _} _ _ _ {_ _ _ _} hp m hm ↦
      action_of_recurrence E hb hf hp m (recurrence_of_killed E hb hr m
        (remove_on_space dvd nz hi m hm))⟩

end LiftingProblem.BT3.Marked
