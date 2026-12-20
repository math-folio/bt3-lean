module
public import LiftingProblem.BT3Iso

/-! # Simultaneous substitution of two copies, over finite fields as well -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Module Filter MvPolynomial
universe u
variable {k K E σ : Type u} [Field k] [Field E] [Field K] [Algebra k E]

def pair (x y : K →+* E) (v : σ → K) : σ ⊕ σ → E :=
  Sum.elim (x ∘ v) (y ∘ v)

def character (x y : K →+* E) (d : (σ ⊕ σ) →₀ ℕ) : (σ → K) →* E where
  toFun v := ∏ i ∈ d.support, (pair x y v i) ^ d i
  map_one' :=
    Finset.prod_eq_one fun i _ ↦ by cases i <;> simp [pair]
  map_mul' v w :=
    (Finset.prod_congr rfl (fun i _ ↦
      show pair x y (v*w) i ^ d i = pair x y v i ^ d i * pair x y w i ^ d i from by
        cases i <;> simp [pair,mul_pow])).trans Finset.prod_mul_distrib

theorem test_character [DecidableEq σ] (x y : K →+* E) (t : K) (i : σ)
    (d : (σ ⊕ σ) →₀ ℕ) :
    character x y d (fun j ↦ if j = i then t else 1) =
      x t ^ d (.inl i) * y t ^ d (.inr i) := by
  classical
  let s := insert (Sum.inl i) (insert (Sum.inr i) d.support)
  let v := fun j ↦ if j = i then t else 1
  have e : character x y d v = ∏ a ∈ s, pair x y v a ^ d a :=
    Finset.prod_subset (fun _ h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      (fun _ _ h ↦ by rw [Finsupp.notMem_support_iff.mp h,pow_zero])
  have z (a : σ ⊕ σ) : pair x y v a ^ d a =
      (if a = Sum.inl i then x t ^ d a else 1) * (if a = Sum.inr i then y t ^ d a else 1) := by
    cases a with
    | inl j => by_cases h : j = i <;> simp [pair,v,h]
    | inr j => by_cases h : j = i <;> simp [pair,v,h]
  rw [e]
  simp only [z,Finset.prod_mul_distrib,Finset.prod_ite_eq']
  simp [s]

def DensePowers (x y : K →+* E) (t : K) : Prop :=
  ∀ a b c d : ℕ, x t ^ a * y t ^ b = x t ^ c * y t ^ d → a = c ∧ b = d

theorem simultaneous {x y : K →+* E} {t : K} (ht : DensePowers x y t)
    (p : MvPolynomial (σ ⊕ σ) k) (hp : p ≠ 0) :
    ∃ v : σ → K, aeval (pair x y v) p ≠ 0 := by
  classical
  have inj : Function.Injective (character (σ := σ) x y) := fun a b e ↦
    have hh (i : σ) := ht _ _ _ _ ((test_character x y t i a).symm.trans
      ((congrArg (fun f : (σ → K) →* E ↦ f (fun j ↦ if j = i then t else 1)) e).trans
        (test_character x y t i b)))
    Finsupp.ext fun i ↦ Sum.rec (fun j ↦ (hh j).1) (fun j ↦ (hh j).2) i
  have lin := (linearIndependent_monoidHom (σ → K) E).comp _ inj
  by_contra! h
  have eq : ∑ a ∈ p.support, algebraMap k E (p.coeff a) •
      (character x y a : (σ → K) → E) = 0 := by
    ext v
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,aeval_def,eval₂_eq]
      using! h v
  exact hp (MvPolynomial.ext p 0 fun a ↦ by
    by_cases ha : a ∈ p.support
    · exact (MvPolynomial.mem_support_iff.mp ha ((algebraMap k E).injective
        ((linearIndependent_iff'.mp lin _ _ eq a ha).trans (map_zero _).symm))).elim
    · simpa using ha)

abbrev first (k : Type u) [Field k] := algebraMap (RatFunc k) (RatFunc (RatFunc k))

theorem independent_powers (k : Type u) [Field k] :
    DensePowers (first k) (Block.second k (RatFunc k)) RatFunc.X :=
  fun a b c d h ↦
    let t := (RatFunc.X : RatFunc k)
    let u := (RatFunc.X : RatFunc (RatFunc k))
    have e : Block.second k (RatFunc k) t = u := by
      simpa only [Polynomial.aeval_X,Polynomial.map_X,RatFunc.algebraMap_X] using
        Block.second_eval (S := RatFunc k) Polynomial.X
    have hx : (algebraMap (RatFunc k) (RatFunc (RatFunc k))) (t^a) * u ^ b =
        (algebraMap (RatFunc k) (RatFunc (RatFunc k))) (t^c) * u ^ d := by
      rw [map_pow,map_pow,← e]; exact h
    have eq : Polynomial.C (t^a) * Polynomial.X ^ b =
        Polynomial.C (t^c) * Polynomial.X ^ d :=
      (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := RatFunc k)))
        (by simpa only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X] using! hx)
    have bd : b = d :=
      (Polynomial.natDegree_C_mul_X_pow b (t^a) (pow_ne_zero _ RatFunc.X_ne_zero)).symm.trans
        ((congrArg Polynomial.natDegree eq).trans
          (Polynomial.natDegree_C_mul_X_pow d _ (pow_ne_zero _ RatFunc.X_ne_zero)))
    have tac : t^a = t^c := Polynomial.C_injective (mul_right_cancel₀
      (pow_ne_zero b Polynomial.X_ne_zero) (bd.symm ▸ eq))
    have pw : (Polynomial.X : Polynomial k)^a = Polynomial.X^c :=
      (transcendental_iff_injective.mp RatFunc.transcendental_X)
        (by simpa only [map_pow,Polynomial.aeval_X] using! tac)
    ⟨by simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree pw,bd⟩

abbrev Conditions (k σ : Type u) [Field k] :=
  Finset {p : MvPolynomial (σ ⊕ σ) k // p ≠ 0}

theorem choices (k σ : Type u) [Field k] :
    ∃ v : Conditions k σ → σ → RatFunc k, ∀ p : MvPolynomial (σ ⊕ σ) k, p ≠ 0 →
      ∀ᶠ s in atTop, aeval (pair (first k) (Block.second k (RatFunc k)) (v s)) p ≠ 0 := by
  classical
  let P := fun s : Conditions k σ ↦ ∏ i ∈ s, i.val
  have hn (s) : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ a.property
  choose v hv using fun s ↦ simultaneous (independent_powers k) (P s) (hn s)
  refine ⟨v,fun p hp ↦ (eventually_ge_atTop ({⟨p,hp⟩} : Conditions k σ)).mono fun s hs ↦ ?_⟩
  have he := hv s
  rw [show P s = _ from rfl,map_prod] at he
  exact (Finset.prod_ne_zero_iff.mp he) ⟨p,hp⟩ (hs (Finset.mem_singleton_self _))

end LiftingProblem.BT3.Parameter
