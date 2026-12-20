module
public import LiftingProblem.BT3MixedEnds

/-! # B2. Opposite flags on four copies of a three-step type -/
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
variable {D : Type u} [Field D] {ι : Type} [Fintype ι] {n : ι → ℕ} {v : ℕ}
    {r : Rows n → Rows n → Prop} {E : Set (Rows n × Rows n)}

structure Fork (r : Rows n → Rows n → Prop) (x y z a b c d : Rows n) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ab : a ≠ b
  cd : c ≠ d
  left : Apart r x a
  right : Apart r y c
  root : x.1 = y.1 ∧ x.1 = z.1
  side : a.1 = b.1 ∧ c.1 = d.1
  ext : x.1 ≠ a.1 ∧ x.1 ≠ c.1

def flags (x y z a b c d : Rows n) (t : D) : Submodule D (Vectors D n 4) where
  carrier := {v | (v x 3 = 0 ∧ v x 1 = v a 0 ∧ v x 2 = v a 1) ∧
    (v y 0 = 0 ∧ v y 2 = v c 2 ∧ v y 1 = v c 3) ∧
    (v b 1 = 0 ∧ v d 3 = 0) ∧
    (v z 2 = v z 0 + v z 1 ∧ v z 3 = v z 0 + t * v z 1)}
  zero_mem' := by simp
  add_mem' := by
    rintro u w ⟨⟨i,j,k⟩,⟨l,m,o⟩,⟨s,h⟩,p,q⟩ ⟨⟨i',j',k'⟩,⟨l',m',o'⟩,⟨s',h'⟩,p',q'⟩
    simp only [Set.mem_ofPred_eq,Pi.add_apply,i,j,k,l,m,o,s,h,p,q,i',j',k',l',m',o',s',h',p',q',
      add_zero,mul_add,true_and]
    constructor <;> ring
  smul_mem' := by
    rintro g u ⟨⟨i,j,k⟩,⟨l,m,o⟩,⟨s,h⟩,p,q⟩
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,i,j,k,l,m,o,s,h,p,q,mul_zero,
      mul_add,mul_left_comm g t,and_self]

variable {x y z a b c d : Rows n} {s t : D}
  {g : ι → (Square D 4)ˣ} {R : Rows n → Rows n → Square D 4}

theorem project_pair [DecidableEq ι] (h : Apart r x a)
    (u : ∀ i, R i i = (g i.1).val) (v : ∀ i j, i ≠ j → ¬ r j i → R i j = 0)
    (f j : Fin 4 → D) (i : Fin 4) :
    applyBlocks R (Pi.single x f + Pi.single a j) x i = ∑ k, (g x.1).val i k * f k := by
  rw [project,u,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h.1,add_zero]
  intro o e
  by_cases w : o = a
  · subst o; exact Or.inl (v _ _ h.1 h.2.2)
  right; simp [e,w]

theorem project_one [DecidableEq ι] (u : ∀ i, R i i = (g i.1).val)
    (x : Rows n) (f : Fin 4 → D) (i : Fin 4) :
    applyBlocks R (Pi.single x f) x i = ∑ k, (g x.1).val i k * f k := by
  rw [project,u,Pi.single_eq_same]
  exact fun j e ↦ .inr (Pi.single_eq_of_ne e _)

theorem Fork.left_flag (h : Fork r x y z a b c d)
    (u : ∀ i, R i i = (g i.1).val) (v : ∀ i j, i ≠ j → ¬ r j i → R i j = 0)
    (m : ∀ w ∈ flags x y z a b c d s, applyBlocks R w ∈ flags x y z a b c d t) :
    (g x.1).val 1 0 = 0 ∧ (g x.1).val 2 0 = 0 ∧ (g x.1).val 3 0 = 0 ∧
    (g x.1).val 2 1 = 0 ∧ (g x.1).val 3 1 = 0 ∧ (g x.1).val 3 2 = 0 := by
  classical
  have o (i j : Rows n) (e : i.1 ≠ j.1) : i ≠ j := fun q ↦ e (q ▸ rfl)
  have xa := h.left.1
  have ya : y ≠ a := o y a (h.root.1 ▸ h.ext.1)
  have za : z ≠ a := o z a (h.root.2 ▸ h.ext.1)
  have xc : x ≠ c := o x c h.ext.2
  have xb : x ≠ b := o x b (h.side.1 ▸ h.ext.1)
  have yb : y ≠ b := o y b (by rw [← h.root.1,← h.side.1]; exact h.ext.1)
  have zb : z ≠ b := o z b (by rw [← h.root.2,← h.side.1]; exact h.ext.1)
  have ab := h.ab
  have q := (m (Pi.single b ![1,0,0,0]) (by
    simp [flags,xb,yb,zb,ab,Pi.single_apply]; split_ifs <;> simp)).2.2.1.1
  rw [project_one u,← h.side.1] at q
  simp [Fin.sum_univ_four] at q
  have p (i j k : D) := (m (Pi.single x ![i,j,k,0] + Pi.single a ![j,k,0,0]) (by
    simp [flags,h.xy.symm,h.xz.symm,xa,xa.symm,ya,za,xc.symm,xb.symm,ab.symm,Pi.single_apply]; split_ifs <;> simp)).1
  have e : Apart r a x := ⟨xa.symm,h.left.2.2,h.left.2.1⟩
  have f := p 1 0 0
  have l := p 0 1 0
  have k := p 0 0 1
  simp only [project_pair h.left u v] at f l k
  simp only [add_comm (Pi.single x _),project_pair e u v] at f l k
  simp [Fin.sum_univ_four,q] at f l k
  exact ⟨f.2.1,f.2.2,f.1,l.2.2,l.1,k.1⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
