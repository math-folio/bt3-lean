module
public import LiftingProblem.BT3LayerTest

/-! # B. Vectors spanning a variable subspace -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {V R D : Type u} [AddCommGroup V] [Module k V]
  [Ring R] [Ring D] [Algebra k R] [Algebra k D]

def copies (l : R →ₐ[k] Module.End k V) (c : ℕ) :
    R →ₐ[k] Module.End k (Fin c → V) where
  toFun a := { toFun := fun x i ↦ l a (x i)
               map_add' := fun x y ↦ funext fun i ↦ map_add (l a) (x i) (y i)
               map_smul' := fun t x ↦ funext fun i ↦ map_smul (l a) t (x i) }
  map_one' := LinearMap.ext fun x ↦ funext fun i ↦ by change l 1 (x i) = _; rw [map_one]; rfl
  map_mul' a b := LinearMap.ext fun x ↦ funext fun i ↦ by
    change l (a*b) (x i) = _; rw [map_mul]; rfl
  map_zero' := LinearMap.ext fun x ↦ funext fun i ↦ by change l 0 (x i) = _; rw [map_zero]; rfl
  map_add' a b := LinearMap.ext fun x ↦ funext fun i ↦ by
    change l (a+b) (x i) = _; rw [map_add]; rfl
  commutes' t := LinearMap.ext fun x ↦ funext fun i ↦ by
    change l (algebraMap k R t) (x i) = _; rw [l.commutes]; rfl

def mix (d : D →ₐ[k] Module.End k V) (c : ℕ) :
    Square D c →ₐ[k] Module.End k (Fin c → V) where
  toFun a := {
    toFun := fun x i ↦ ∑ j, d (a i j) (x j)
    map_add' := fun x y ↦ funext fun i ↦ by simp [map_add,Finset.sum_add_distrib]
    map_smul' := fun t x ↦ funext fun i ↦ by simp [Finset.smul_sum] }
  map_one' := LinearMap.ext fun x ↦ funext fun i ↦ by
    change ∑ j, d ((1 : Square D c) i j) (x j) = x i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ n
      simp [Ne.symm n]
    · simp
  map_zero' := LinearMap.ext fun x ↦ funext fun i ↦ by
    change ∑ j, d ((0 : Square D c) i j) (x j) = 0
    simp
  map_add' a b := LinearMap.ext fun x ↦ funext fun i ↦ by
    change ∑ j, d ((a+b) i j) (x j) = ∑ j, d (a i j) (x j) + ∑ j, d (b i j) (x j)
    simp [Finset.sum_add_distrib]
  map_mul' a b := LinearMap.ext fun x ↦ funext fun i ↦ by
    change ∑ j, d ((a*b) i j) (x j) = ∑ j, d (a i j) (∑ s, d (b j s) (x s))
    simp only [Matrix.mul_apply,map_sum,map_mul,LinearMap.sum_apply,mul_apply_eq_comp]
    rw [Finset.sum_comm]
  commutes' t := LinearMap.ext fun x ↦ funext fun i ↦ by
    change ∑ j, d ((algebraMap k (Square D c) t) i j) (x j) = t • x i
    rw [Algebra.algebraMap_eq_smul_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ n
      simp [Ne.symm n]
    · simp

def columns (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (h : ∀ r s, Commute (l r) (d s)) (c : ℕ) :
    Actions k R (Square D c) (Fin c → V) :=
  ⟨copies l c,mix d c,fun a b ↦ LinearMap.ext fun x ↦ funext fun i ↦ by
    change l a (∑ j, d (b i j) (x j)) = ∑ j, d (b i j) (l a (x j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (h a (b i j)).eq (x j)⟩


variable {c : ℕ}

def generated (d : D →ₐ[k] Module.End k V) (x : Fin c → V) : Submodule k V where
  carrier := {v | ∃ a : Fin c → D, ∑ i, d (a i) (x i) = v}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by simp [Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro t _ ⟨a,rfl⟩
    exact ⟨t • a,by simp [Finset.smul_sum]⟩

theorem generator_mem (d : D →ₐ[k] Module.End k V) (x : Fin c → V) (i : Fin c) :
    x i ∈ generated d x := by
  refine ⟨fun j ↦ (1 : Square D c) i j,?_⟩
  exact congrFun (DFunLike.congr_fun (map_one (mix d c)) x) i

theorem generated_stable (d : D →ₐ[k] Module.End k V) (x : Fin c → V) (r : D) :
    ∀ y ∈ generated d x, d r y ∈ generated d x := by
  rintro _ ⟨a,rfl⟩
  exact ⟨fun i ↦ r * a i,by simp only [map_mul,mul_apply_eq_comp,map_sum]⟩

theorem homogeneous_of_repeat (s : Setoid ℕ)
    (h : ∀ f : ℕ → ℕ, ∃ i j, i ≠ j ∧ s.r (f i) (f j)) :
    ∃ e : ℕ ↪ ℕ, ∀ i j, s.r (e i) (e j) := by
  let f := Quotient.mk s
  cases finite_or_infinite (Quotient s) with
  | inl _ =>
    obtain ⟨e,t,he⟩ := infinite_fiber f
    exact ⟨e,fun i j ↦ Quotient.exact ((he i).trans (he j).symm)⟩
  | inr _ =>
    let g := Infinite.natEmbedding (Quotient s)
    obtain ⟨i,j,n,m⟩ := h (fun i ↦ (g i).out)
    exact False.elim (n (g.injective ((Quotient.out_eq (g i)).symm.trans
      ((Quotient.sound (s := s) m).trans (Quotient.out_eq (g j))))))

theorem column_dimension [Infinite k] [Module.Finite k V] [Module.Finite k R] [Module.Finite k D] [Nontrivial R]
    (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (h : ∀ r s, Commute (l r) (d s)) (c : ℕ)
    (o : ∀ x : ℕ → Fin c → V, ∃ e : ℕ ↪ ℕ, ∀ i j, ∃ a : Rˣ,
      ∀ b, l a.val (x (e j) b) ∈ generated d (x (e i))) :
    c * finrank k V < finrank k R + c*c*finrank k D := by
  have g : (columns l d h c).Orbits := by
    intro x
    obtain ⟨e,t⟩ := o x
    refine ⟨e,fun i j ↦ ?_⟩
    obtain ⟨a,ha⟩ := t i j
    choose b hb using (show ∀ u, ∃ v : Fin c → D,
      ∑ z, d (v z) (x (e i) z) = l a.val (x (e j) u) from ha)
    exact ⟨a,Matrix.of b,funext fun u ↦ (hb u).symm⟩
  simpa only [Square,finrank_pi_fintype,finrank_matrix,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using Actions.dimension _ g

end Subspace
end LiftingProblem.BT3.FinitePart
