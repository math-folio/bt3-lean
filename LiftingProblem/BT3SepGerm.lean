module
public import LiftingProblem.BT3General
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # H. Finite subextensions in a separable ultrapower -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module LinearMap
universe u
variable {k S : Type u} {ι : Type*} [Field k] [Field S] [Algebra k S] [Algebra.IsSeparable k S]
  (p : ℕ) [ExpChar k p]

theorem extraction (f : Dual k S) : ∃ g : Dual k S, ∀ a, g (a ^ p) = f a ^ p :=
  let b := Module.Free.chooseBasis k S
  let d := b.mapPowExpCharPowOfIsSeparable p 1
  let g := d.constr k (fun i ↦ f (b i) ^ p)
  have he (i) : d i = b i ^ p := by
    simp only [d,Basis.mapPowExpCharPowOfIsSeparable,Basis.coe_mk,pow_one]
  haveI := expChar_of_injective_algebraMap (algebraMap k S).injective p
  ⟨g,fun a ↦ Submodule.span_induction (s := Set.range b) (p := fun x _ ↦ g (x^p) = f x ^ p)
    (fun _ ⟨i,hi⟩ ↦ by rw [← hi,← he]; exact d.constr_basis _ _ _)
    (by simp only [map_zero,zero_pow (expChar_pos k p).ne'])
    (fun x y _ _ hx hy ↦ by rw [add_pow_expChar,map_add,hx,hy,map_add,add_pow_expChar])
    (fun r x _ h ↦ by rw [smul_pow,map_smul,h,map_smul,smul_eq_mul,smul_eq_mul,mul_pow])
    (show a ∈ Submodule.span k (Set.range b) by rw [b.span_eq]; exact Submodule.mem_top)⟩

variable [Fintype ι] [DecidableEq ι]

def equations (c : ι → k) : Submodule k (ι → k) where
  carrier := {v | ∑ i, c i * v i ^ p = 0}
  zero_mem' := by simp [zero_pow (expChar_pos k p).ne']
  add_mem' := fun {v w} h g ↦ by
    simp only [Set.mem_ofPred_eq,Pi.add_apply,add_pow_expChar,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) h g).trans (add_zero _)
  smul_mem' := fun r v h ↦ by
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm (c _),
      ← Finset.mul_sum]
    exact (congrArg (r ^ p * ·) h).trans (mul_zero _)

theorem relation {c : ι → k} {j : ι} (hc : c j ≠ 0) :
    ∃ a : ι → k, a ≠ 0 ∧ ∀ v : ι → S, ∑ i, c i • v i ^ p = 0 → ∑ i, a i • v i = 0 :=
  have hn : equations p c ≠ ⊤ := fun e ↦
    have he : Pi.single j 1 ∈ equations p c := e.symm ▸ Submodule.mem_top
    hc (by simpa [equations,Pi.single_apply,ite_pow,zero_pow (expChar_pos k p).ne'] using he)
  let ⟨f,hf,van⟩ := (equations p c).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let a : ι → k := fun i ↦ f (Pi.single i 1)
  have rep (v : ι → k) : f v = ∑ i, a i * v i :=
    have e : v = ∑ i, v i • Pi.single i (1 : k) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    (congrArg f e).trans ((map_sum f _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (map_smul f _ _).trans (mul_comm _ _)))
  ⟨a,fun e ↦ hf (LinearMap.ext fun v ↦ by simp [rep,e]),
    fun v eq ↦ (Module.forall_dual_apply_eq_zero_iff k _).mp fun l ↦
      let ⟨g,hg⟩ := extraction p l
      have hv : (l ∘ v) ∈ equations p c := by
        simp only [equations,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq,Function.comp_apply,← hg,← smul_eq_mul,← map_smul,← map_sum,eq,map_zero]
      have hz : f (l ∘ v) = 0 := van hv
      by simpa only [map_sum,map_smul,smul_eq_mul,Function.comp_apply] using
        (rep (l ∘ v)).symm.trans hz⟩

variable {α : Type*} {l : Filter α}

scoped instance germAlgebra : Algebra k (Germ l S) :=
  Algebra.ofModule (fun r x y ↦ Germ.inductionOn x fun f ↦ Germ.inductionOn y fun g ↦
    congrArg (Germ.ofFun (l := l)) (smul_mul_assoc r f g))
    (fun r x y ↦ Germ.inductionOn x fun f ↦ Germ.inductionOn y fun g ↦
      congrArg (Germ.ofFun (l := l)) (mul_smul_comm r f g))

def germs (k : Type u) [Field k] (l : Filter α) (S : Type u) [Field S] [Algebra k S] :
    (α → S) →ₐ[k] Germ l S :=
  { Germ.coeRingHom l with
    commutes' := fun c ↦ congrArg (Germ.ofFun (l := l))
      (show algebraMap k (α → S) c = c • (1 : α → S) from (Algebra.algebraMap_eq_smul_one c)) }

theorem represents {S : Type*} (v : Germ l S) : ∃ f : α → S, Germ.ofFun f = v :=
  Germ.inductionOn v fun f ↦ ⟨f,rfl⟩

omit [DecidableEq ι] in
theorem germ_pow {v : ι → Germ l S} (hv : LinearIndependent k v) :
    LinearIndependent k (fun i ↦ v i ^ p) := by
  classical
  choose w hw using fun i ↦ represents (v i)
  have eq : ∀ i, germs k l S (w i) = v i := hw
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ Classical.byContradiction fun ne ↦ ?_
  obtain ⟨a,na,ha⟩ := relation (S := S) p ne
  have h : germs k l S (∑ i, c i • w i ^ p) = 0 := by
    simpa only [map_sum,map_smul,map_pow,eq] using hc
  have hg : germs k l S (∑ i, a i • w i) = 0 :=
    Germ.coe_eq.mpr (((Germ.coe_eq (l := l) (f := ∑ i, c i • w i ^ p)
      (g := 0)).mp h).mono fun x hx ↦ by
        simp only [Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,Pi.zero_apply] at hx ⊢
        exact ha (fun i ↦ w i x) hx)
  exact na (_root_.funext (Fintype.linearIndependent_iff.mp hv a (by
    simpa only [map_sum,map_smul,eq] using hg)))

theorem geometrically_separable (k S : Type u) [Field k] [Field S] [Algebra k S]
    [Algebra.IsSeparable k S] (U : Ultrafilter α) :
    Algebra.IsTranscendentalSeparable k (Germ U.toFilter S) := by
  obtain ⟨q,hq⟩ := ExpChar.exists k
  cases hq with
  | zero => exact inferInstance
  | prime hp =>
    have : ExpChar k q := ExpChar.prime hp
    refine ⟨fun L _ ↦ ?_⟩
    have h (a : Finset L) (ha : LinearIndepOn k _root_.id (a : Set L)) :
        LinearIndepOn k (· ^ q) (a : Set L) :=
      have hv : LinearIndependent k (fun i : a ↦ i.val) := ha
      have hv' := hv.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr L.val.injective)
      LinearIndependent.of_comp L.val.toLinearMap (by
        simpa only [Function.comp_def,AlgHom.toLinearMap_apply,map_pow] using! germ_pow q hv')
    obtain ⟨s,hs,sep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType q hp h
    exact ⟨↑s,hs,sep⟩

end LiftingProblem.BT3.Parameter
