module
public import LiftingProblem.BT3ScalarThrough

/-! # B. A common scalar on the flag, and the two exceptional directions -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}

def Stable (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) (P : Submodule k V) :=
  Invariant l P ∧ Invariant d P

def Step (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (i : Head R ≃ₐ[k] D) (P Q : Submodule k V) :=
  Stable l d Q ∧ Q ≤ P ∧ finrank k Q + finrank k D = finrank k P ∧
    ∀ r, ∀ x ∈ P, l r x - d (i (headMap k R r)) x ∈ Q

def Flag (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) :=
  ∃ i : Head R ≃ₐ[k] D, ∀ P : Submodule k V, Stable l d P → P ≠ ⊥ →
    ∃ Q : Submodule k V, Step l d i P Q

def Chain (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) :=
  ∀ P Q : Submodule k V, Stable l d P → Stable l d Q → P ≤ Q ∨ Q ≤ P

def Types (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) :=
  let v := finrank k V
  let a := finrank k (Head R)
  let b := finrank k D
  Chain l d ∧
    ((a = b ∧ (v = b ∨ v = 2*b ∨ v = 3*b) ∧ Flag l d) ∨
      ∃ z : Killed l, (v = a ∧ DegreeJump k a b ∧ Through d (headAct z)) ∨
        (v = b ∧ DegreeJump k b a ∧ Through (headAct z) d))

variable [IsSepClosed k] [Module.Finite k V] [Module.Finite k R] [Module.Finite k D]
    [Nontrivial V]

theorem Limit.flag (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D) :
    Flag l d := by
  obtain ⟨i,_⟩ := top_embedding t f h c eq
  refine ⟨i,fun P a p ↦ ?_⟩
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr p
  obtain ⟨j,M,u,w,dim,z⟩ := top_embedding (t.sub a.1 a.2) f h (sub_commute a.1 a.2 c) eq
  have e : j = i := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (agree f h j.toAlgHom i.toAlgHom) x
  subst j
  refine ⟨M.map P.subtype,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro r _ ⟨x,b,rfl⟩
    exact ⟨_,u r x b,rfl⟩
  · rintro s _ ⟨x,b,rfl⟩
    exact ⟨_,w s x b,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [Submodule.finrank_map_subtype_eq]
    exact dim
  · exact fun r x m ↦ ⟨_,z r ⟨x,m⟩,rfl⟩

theorem Limit.types (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) : Types l d := by
  rcases shape_of_tests f h c t with ⟨eq,m⟩ | ⟨z,m⟩
  · exact ⟨fun _ _ a b ↦ t.chain f h c eq a.1 a.2 b.1 b.2,
      Or.inl ⟨eq,m,t.flag f h c eq⟩⟩
  have g := head_commute z c
  rcases m with ⟨v,u⟩ | ⟨v,u⟩
  · have tr (P : Submodule k V) (a : Stable l d P) : P = ⊥ ∨ P = ⊤ :=
      inv_trivial (d := headAct z) f v fun r ↦
        let ⟨w,e⟩ := Ideal.Quotient.mk_surjective r
        e ▸ a.1 w
    exact ⟨fun P Q a _ ↦ (tr P a).imp (fun (e : P = ⊥) ↦ e.le.trans bot_le) (fun (e : P = ⊤) ↦ le_top.trans e.ge),
      Or.inr ⟨z,Or.inl ⟨v,u,through f v (fun s r ↦ (g r s).symm)⟩⟩⟩
  · exact ⟨fun P Q a _ ↦ (inv_trivial h v a.2).imp
      (fun (e : P = ⊥) ↦ e.le.trans bot_le) (fun (e : P = ⊤) ↦ le_top.trans e.ge),
      Or.inr ⟨z,Or.inr ⟨v,u,through h v g⟩⟩⟩

end Subspace
end LiftingProblem.BT3.FinitePart
