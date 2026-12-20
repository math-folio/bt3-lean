module
public import LiftingProblem.BT3BoundProduct

/-! # B3. The two factors have unique partners -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace
namespace Direct
open LiftingProblem.BT3.FinitePart.Subspace.Triangle
variable {D : Type u} [Field D] [Algebra k D]
    {L R : Subalgebra k (Square D 3)} {S T : Submodule k (Square D 3)}

namespace Grid

variable {n p : ℕ} {M : Submodule k (Matrix (Fin p) (Fin n) D)}

variable {q : ℕ} {N : Submodule k (Matrix (Fin q) (Fin p) D)}
  {P : Submodule k (Matrix (Fin q) (Fin n) D)}
  {i r : Fin q} {j v : Fin n} {t u s : Fin p}

def Strong (M : Submodule k (Matrix (Fin p) (Fin n) D))
    (t : Fin p) (j : Fin n) (u : Fin p) (v : Fin n) :=
  Bound M t j ∧ Bound M u v ∧ t ≠ u ∧
    ∀ a b, Bound M a b → (a = t ∧ b = j) ∨ (a = u ∧ b = v)

theorem Strong.other (h : Strong M t j u v) {a b} (f : Bound M a b) (e : t ≠ a) :
    a = u ∧ b = v := (h.2.2.2 a b f).resolve_left fun k ↦ e k.1.symm

theorem Regular.partner (h : Regular M) (z : Bound M t j) :
    ∃ u v, Bound M u v ∧ t ≠ u := by
  obtain ⟨u,v,p,k⟩ := z.other h.scaling
  exact ⟨u,v,p,fun t ↦ k.elim (· t.symm) (· ((h.moves.unique z p).mp t).symm)⟩

theorem Product.strong (h : Product M N P) (z : Bound P i j) (a : Live M t j) (b : Live N i t) :
    ∃ r u v, Strong M t j u v ∧ Strong N i t r u ∧ Bound P r v := by
  obtain ⟨l,m⟩ := h.factors z a b
  obtain ⟨u,v,p,e⟩ := h.source.partner l
  obtain ⟨r,s,q,f⟩ := h.target.partner m
  obtain ⟨rfl,w⟩ := h.matching z l m p q e f
  refine ⟨r,u,v,⟨l,p,e,?_⟩,⟨m,q,f,?_⟩,w⟩
  · intro x y o
    by_cases g : t = x
    · exact .inl ⟨g.symm,(h.source.moves.unique o l).mp g.symm⟩
    have i := (h.matching z l m o q g f).1
    exact .inr ⟨i,(h.source.moves.unique o p).mp i⟩
  intro x y o
  by_cases g : i = x
  · exact .inl ⟨g.symm,(h.target.moves.unique o m).mp g.symm⟩
  have i := (h.matching z l m p o e g).1.symm
  exact .inr ⟨(h.target.moves.unique o q).mpr i,i⟩

theorem Strong.symm (h : Strong M t j u v) : Strong M u v t j :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun _ _ p ↦ (h.2.2.2 _ _ p).symm⟩

theorem Product.double (h : Product M N P) (l : Strong M t j u v) (m : Strong N i t r u)
    (z : Bound P i j) :
    ∃ x ∈ M, ∃ y ∈ N, (y*x) i j ≠ 0 ∧ (y*x) r v ≠ 0 ∧
      ∀ a b, (y*x) a b ≠ 0 → (a = i ∧ b = j) ∨ (a = r ∧ b = v) := by
  have e := l.2.2.1
  have f := m.2.2.1
  obtain ⟨x,q,a,b,g⟩ := h.source.two l.1 l.2.1 e
  obtain ⟨y,w,c,d,k⟩ := h.target.two m.1 m.2.1 f
  have jv := mt (h.source.moves.unique l.1 l.2.1).mpr e
  have nz : (y*x) i j ≠ 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single t]
    · exact mul_ne_zero c a
    · intro o _ n
      have r : x o j = 0 := by
        by_contra p
        exact (g _ _ p).elim (fun h ↦ n h.1) (fun h ↦ jv h.2)
      rw [r,mul_zero]
    simp
  have supp (i' j') (v' : (y*x) i' j' ≠ 0) :
      (i' = i ∧ j' = j) ∨ (i' = r ∧ j' = v) := by
    rw [Matrix.mul_apply] at v'
    obtain ⟨o,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero v'
    obtain ⟨p₁,p₂⟩ := mul_ne_zero_iff.mp p
    have x₁ := k _ _ p₁
    have x₂ := g _ _ p₂
    grind
  obtain ⟨r',v',v₀,_,o⟩ := another h.result.scaling z (h.mul _ q _ w) nz
  obtain ⟨rfl,rfl⟩ := (supp _ _ v₀).resolve_left fun p ↦ o.elim (· p.1) (· p.2)
  exact ⟨x,q,y,w,nz,v₀,supp⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
