module
public import LiftingProblem.BT3FiberMatrix

/-! # B. Simultaneous tests on successive quotients -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V W : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {S T H : Type u} [Ring S] [Ring T] [Ring H] [Algebra k S] [Algebra k T] [Algebra k H]

def pairMap : (Module.End k V × Module.End k W) →ₐ[k] Module.End k (V × W) where
  toFun f := f.1.prodMap f.2
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def Actions.pair (f : Actions k H S V) (g : Actions k H T W) :
    Actions k H (S × T) (V × W) where
  left := pairMap.comp (f.left.prod g.left)
  right := pairMap.comp ((f.right.comp (AlgHom.fst k S T)).prod
    (g.right.comp (AlgHom.snd k S T)))
  commute r s := LinearMap.ext fun x ↦ Prod.ext
    (DFunLike.congr_fun (f.commute r s.1).eq x.1) (DFunLike.congr_fun (g.commute r s.2).eq x.2)

abbrev Head (R : Type u) [Ring R] := R ⧸ Ring.jacobson R

def headMap (k R : Type u) [Field k] [Ring R] [Algebra k R] : R →ₐ[k] Head R :=
  Ideal.Quotient.mkₐ k _

def Eqns (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    {n c : ℕ} (r : Square R n) (s : Square D c) (x y : Fin c → Fin n → V) :=
  ∀ b z, ∑ i, l (r z i) (x b i) = ∑ j, d (s b j) (y j z)

/-- One matrix on the head acts on every summand. Each summand has
its own right action on generators. The excess is the dimension of
the parameter space minus the dimension of the right algebra. -/
def Test (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) (n b : ℕ) : Prop :=
  ∃ (Z S : Type u) (_ : AddCommGroup Z) (_ : Module k Z) (_ : Ring S) (_ : Algebra k S)
    (_ : Module.Finite k Z) (_ : Module.Finite k S)
    (g : Actions k (Square (Head R) n) S Z) (c : ℕ) (f : Z → Fin c → Fin n → V),
    finrank k Z = finrank k S + b ∧
    ∀ (r : Square R n) (s : Square D c) x y, Eqns l d r s (f x) (f y) →
      ∃ t : S, g.left ((headMap k R).mapMatrix r) x = g.right t y


variable {Y : Type u} [AddCommGroup Y] [Module k Y]
  {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {l₁ : R →ₐ[k] Module.End k W} {d₁ : D →ₐ[k] Module.End k W}
  {l₂ : R →ₐ[k] Module.End k Y} {d₂ : D →ₐ[k] Module.End k Y}
  {n c e a b : ℕ}

structure Slice (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (l₁ : R →ₐ[k] Module.End k W) (d₁ : D →ₐ[k] Module.End k W) where
  inc : W →ₗ[k] V
  proj : V →ₗ[k] W
  left : ∀ r x, proj (l r (inc x)) = l₁ r x
  right : ∀ s x, proj (d s (inc x)) = d₁ s x

def stack (p : Slice l d l₁ d₁) (q : Slice l d l₂ d₂)
    (x : Fin c → Fin n → W) (y : Fin e → Fin n → Y) : Fin (c+e) → Fin n → V :=
  Fin.append (fun b i ↦ p.inc (x b i)) (fun b i ↦ q.inc (y b i))

theorem eqns_split (p : Slice l d l₁ d₁) (q : Slice l d l₂ d₂)
    (h : ∀ s y, p.proj (d s (q.inc y)) = 0) (g : ∀ s x, q.proj (d s (p.inc x)) = 0)
    {x x' : Fin c → Fin n → W} {y y' : Fin e → Fin n → Y}
    {r : Square R n} {s : Square D (c+e)}
    (m : Eqns l d r s (stack p q x y) (stack p q x' y')) :
    Eqns l₁ d₁ r (s.submatrix (Fin.castAdd e) (Fin.castAdd e)) x x' ∧
    Eqns l₂ d₂ r (s.submatrix (Fin.natAdd c) (Fin.natAdd c)) y y' := by
  constructor
  · intro i j
    have u := congrArg p.proj (m (Fin.castAdd e i) j)
    rw [Fin.sum_univ_add (fun b ↦ d _ (stack p q x' y' b j))] at u
    simpa only [Matrix.submatrix_apply,stack,Fin.append_left,Fin.append_right,map_add,map_sum,p.left,p.right,h,
      Finset.sum_const_zero,add_zero] using u
  · intro i j
    have u := congrArg q.proj (m (Fin.natAdd c i) j)
    rw [Fin.sum_univ_add (fun b ↦ d _ (stack p q x' y' b j))] at u
    simpa only [Matrix.submatrix_apply,stack,Fin.append_left,Fin.append_right,map_add,map_sum,q.left,q.right,g,
      Finset.sum_const_zero,zero_add] using u

theorem Test.add (p : Slice l d l₁ d₁) (q : Slice l d l₂ d₂)
    (h : ∀ s y, p.proj (d s (q.inc y)) = 0) (g : ∀ s x, q.proj (d s (p.inc x)) = 0)
    (a₁ : Test l₁ d₁ n a) (a₂ : Test l₂ d₂ n b) : Test l d n (a+b) := by
  obtain ⟨Z,S,_,_,_,_,_,_,f,c,v,hv,hf⟩ := a₁
  obtain ⟨Z',S',_,_,_,_,_,_,f',e,w,hw,hf'⟩ := a₂
  refine ⟨Z × Z',S × S',inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,f.pair f',c+e,fun x ↦ stack p q (v x.1) (w x.2),?_,?_⟩
  · rw [finrank_prod,finrank_prod,hv,hw,add_add_add_comm]
  intro r s x y m
  obtain ⟨u,u'⟩ := eqns_split p q h g m
  obtain ⟨t,ht⟩ := hf r _ _ _ u
  obtain ⟨t',ht'⟩ := hf' r _ _ _ u'
  exact ⟨(t,t'),Prod.ext ht ht'⟩


theorem commute_copies (u : H →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (h : ∀ r s, Commute (u r) (d s)) (n : ℕ) (r : Square H n) (s : D) :
    Commute (mix u n r) (copies d n s) :=
  LinearMap.ext fun x ↦ funext fun i ↦
    (show ∑ j, u (r i j) (d s (x j)) = d s (∑ j, u (r i j) (x j)) from
      (Finset.sum_congr rfl (fun j _ ↦ DFunLike.congr_fun (h (r i j) s).eq (x j))).trans
        (map_sum (d s) _ _).symm)

theorem Test.single [Module.Finite k V] [Module.Finite k D]
    (h : ∀ r s, Commute (l r) (d s)) (z : ∀ r ∈ Ring.jacobson R, l r = 0) :
    Test l d (2 * finrank k D) (finrank k V ^ 2 * finrank k D) := by
  let u := Ideal.Quotient.liftₐ _ l z
  have hc (r : Head R) (s : D) : Commute (u r) (d s) := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact h y s
  let n := 2 * finrank k D
  let c := finrank k V
  let a := columns (mix u n) (copies d n) (commute_copies u d hc n) c
  refine ⟨Fin c → Fin n → V,Square D c,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,a,c,id,?_,fun r s x y e ↦ ⟨s,?_⟩⟩
  · simp only [Square,finrank_pi_fintype,finrank_matrix,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,n,c]
    ring
  exact funext fun b ↦ funext fun i ↦ (e b i).trans
    (Finset.sum_apply i Finset.univ (fun j ↦ copies d n (s b j) (y j))).symm

end Subspace
end LiftingProblem.BT3.FinitePart
