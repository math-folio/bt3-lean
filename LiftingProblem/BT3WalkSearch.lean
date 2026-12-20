module
public import LiftingProblem.BT3WalkClose

/-! # B2. Following active stages until a return or a free end -/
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

namespace Direct.Mixed
variable {D : Type u} [Field D] {ι : Type} {n : ι → ℕ} {v : ℕ}
    {r : Rows n → Rows n → Prop} {E : Set (Rows n × Rows n)}

variable {x y a b c d : Rows n} {V W : Set ι} {F : Set (Rows n × Rows n)}

def Spares (x : Rows n) := ∃ a b : Rows n,
  x.1 = a.1 ∧ x.1 = b.1 ∧ x ≠ a ∧ x ≠ b ∧ a ≠ b

structure Active (r : Rows n → Rows n → Prop) (P : Set (Rows n)) : Prop where
  edge : ∀ x ∈ P, ∃ y ∈ P, Apart r x y ∧ x.1 ≠ y.1
  next : ∀ x ∈ P, Spares x ∨ ∃ y ∈ P, x.1 = y.1 ∧ x ≠ y

variable {P : Set (Rows n)} [IsStrictOrder _ r]

def Found (r : Rows n → Rows n → Prop) (P : Set (Rows n)) :=
  ∃ x ∈ P, ∃ V, Base.{u} r V x

def ReturnTo (r : Rows n → Rows n → Prop) (P : Set (Rows n)) (V : Set ι) (x : Rows n) :=
  ∃ y ∈ P, y.1 ∉ V ∧ ∃ W ⊆ V, Through.{u} r W x y

theorem Active.search (ex : Exclusions.{u} r) (h : Active r P)
    (U : Finset ι) (m : x ∈ P) (o : x.1 ∉ U) :
    (Ready.{u} r (↑U) x ∧ Found.{u} r P) ∨ ReturnTo.{u} r P (↑U) x := by
  classical
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    obtain ⟨b,mb,z,v⟩ := h.edge _ m
    by_cases w : b.1 ∈ U
    swap
    · exact .inr ⟨b,mb,w,∅,Set.empty_subset _,.inl ⟨rfl,z⟩⟩
    have link (V : Set ι) (l : V ⊆ ↑U) (p : Base.{u} r V b) :
        Ready.{u} r (↑U) x ∧ Found.{u} r P :=
      ⟨(p.link z (fun g ↦ o (l g))).mono l,b,mb,V,p⟩
    rcases h.next _ mb with ⟨a,c,e,f,i,j,k⟩|⟨a,ma,e,f⟩
    · exact .inl (link _ (Set.singleton_subset_iff.mpr w) (Base.pair e f i j k))
    have ea : a.1 ∉ U.erase b.1 := by simp [← e]
    have sub : Insert.insert a.1 (↑(U.erase b.1) : Set ι) ⊆ ↑U := by
      rw [← e]
      simp [w]
    rcases ih _ (Finset.erase_ssubset w) ma ea with ⟨g,t⟩|⟨y,my,ny,V,l,p⟩
    · exact .inl ⟨(g.cons z e f ea (fun q ↦ o (sub q))).mono sub,t⟩
    have na : a.1 ∉ V := fun g ↦ ea (l g)
    have s : Insert.insert a.1 V ⊆ ↑U := Set.Subset.trans (Set.insert_subset_insert l) sub
    by_cases eq : y.1 = a.1
    · by_cases u : a = y
      · subst y
        exact .inl (link _ s (p.base e f na))
      exact (p.block ex (Wire.empty (V := ∅) eq.symm) (by simp) na (eq.symm ▸ na) u).elim
    right
    refine ⟨y,my,?_,_,s,p.cons z e f na⟩
    intro b
    exact ny (Finset.mem_erase.mpr ⟨fun q ↦ eq (q.trans e),b⟩)

variable [Fintype ι]

theorem Active.follow (ex : Exclusions.{u} r) (h : Active r P)
    (V : Set ι) (m : x ∈ P) (o : x.1 ∈ V) :
    (Ready.{u} r Vᶜ x ∧ Found.{u} r P) ∨ ReturnTo.{u} r P Vᶜ x := by
  classical
  simpa using h.search ex (Vᶜ).toFinset m (by simp [o])

theorem Active.found (ex : Exclusions.{u} r) (h : Active r P) (m : x ∈ P) : Found.{u} r P := by
  rcases h.follow ex {x.1} m rfl with ⟨_,q⟩|⟨y,_,n,V,l,p⟩
  · exact q
  have e : y.1 = x.1 := by simpa using n
  have o : x.1 ∉ V := fun w ↦ l w rfl
  by_cases t : x = y
  · subst y
    rcases h.next _ m with ⟨a,b,u,v,i,j,k⟩|⟨a,b,u,v⟩
    · exact ⟨x,m,_,Base.pair u v i j k⟩
    exact ⟨a,b,_,p.base u.symm v.symm o⟩
  exact (p.block ex (Wire.empty (V := ∅) e.symm) (by simp) o (e.symm ▸ o) t).elim

theorem Exclusions.no_active (ex : Exclusions.{u} r) (h : Active r P) (m : x ∈ P) : False := by
  obtain ⟨a,b,V,k⟩ := h.found ex m
  rcases h.follow ex V b k.mem with ⟨q,_⟩|⟨y,_,n,W,l,p⟩
  · exact k.block ex q.finish disjoint_compl_right
  have e : y.1 ∈ V := by simpa using n
  have o : a.1 ∉ W := fun z ↦ l z k.mem
  have w : Disjoint V W := Set.disjoint_left.mpr fun _ i j ↦ l j i
  by_cases g : a = y
  · subst y
    exact k.block ex (p.finish o) w
  exact p.block ex (k.access y e (Ne.symm g)) w.symm o (fun z ↦ l z e) g

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
