module
public import LiftingProblem.BT3MixedFlags

/-! # B2. The obstruction at two stages of the same three-step type -/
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

variable {x y z a b c d : Rows n} {s t : D}
  {g : ι → (Square D 4)ˣ} {R : Rows n → Rows n → Square D 4}

theorem Fork.right_flag (h : Fork r x y z a b c d)
    (u : ∀ i, R i i = (g i.1).val) (v : ∀ i j, i ≠ j → ¬ r j i → R i j = 0)
    (m : ∀ w ∈ flags x y z a b c d s, applyBlocks R w ∈ flags x y z a b c d t) :
    (g x.1).val 2 3 = 0 ∧ (g x.1).val 1 3 = 0 ∧ (g x.1).val 0 3 = 0 ∧
    (g x.1).val 1 2 = 0 ∧ (g x.1).val 0 2 = 0 ∧ (g x.1).val 0 1 = 0 := by
  classical
  have o (i j : Rows n) (e : i.1 ≠ j.1) : i ≠ j := fun q ↦ e (q ▸ rfl)
  have yc := h.right.1
  have xc : x ≠ c := o x c h.ext.2
  have zc : z ≠ c := o z c (h.root.2 ▸ h.ext.2)
  have yd : y ≠ d := o y d (by rw [← h.root.1,← h.side.2]; exact h.ext.2)
  have xd : x ≠ d := o x d (h.side.2 ▸ h.ext.2)
  have zd : z ≠ d := o z d (by rw [← h.root.2,← h.side.2]; exact h.ext.2)
  have ya : y ≠ a := o y a (h.root.1 ▸ h.ext.1)
  have yb : y ≠ b := o y b (by rw [← h.root.1,← h.side.1]; exact h.ext.1)
  have cd := h.cd
  have q := (m (Pi.single d ![0,0,1,0]) (by
    simp [flags,xd,yd,zd,cd,Pi.single_apply]; split_ifs <;> simp)).2.2.1.2
  rw [project_one u,← h.side.2] at q
  simp [Fin.sum_univ_four] at q
  have p (i j k : D) := (m (Pi.single y ![0,k,j,i] + Pi.single c ![0,0,j,k]) (by
    simp [flags,h.xy,h.yz.symm,yc,yc.symm,xc,zc,ya.symm,yb.symm,yd.symm,cd.symm,Pi.single_apply]
    split_ifs <;> simp)).2.1
  have e : Apart r c y := ⟨yc.symm,h.right.2.2,h.right.2.1⟩
  have f := p 1 0 0
  have l := p 0 1 0
  have k := p 0 0 1
  simp only [project_pair h.right u v] at f l k
  simp only [add_comm (Pi.single y _),project_pair e u v] at f l k
  simp [Fin.sum_univ_four,q,← h.root.1] at f l k
  exact ⟨f.2.1,f.2.2,f.1,l.2.2,l.1,k.1⟩

theorem Test.no_fork [Infinite D] (nf : Test D r) (h : Fork r x y z a b c d) : False := by
  classical
  let o := Infinite.natEmbedding D
  obtain ⟨p,q,nepq,g,R,u,v,m⟩ := nf 4 (fun i ↦ flags x y z a b c d (o i))
  obtain ⟨e10,e20,e30,e21,e31,e32⟩ := h.left_flag u v m
  obtain ⟨e23,e13,e03,e12,e02,e01⟩ := h.right_flag u v m
  have l (i j : Rows n) (e : i.1 ≠ j.1) : i ≠ j := fun t ↦ e (t ▸ rfl)
  have za := l z a (by rw [← h.root.2]; exact h.ext.1)
  have zc := l z c (by rw [← h.root.2]; exact h.ext.2)
  have zb := l z b (by rw [← h.root.2,← h.side.1]; exact h.ext.1)
  have zd := l z d (by rw [← h.root.2,← h.side.2]; exact h.ext.2)
  have j (i k : D) := (m (Pi.single z ![i,k,i+k,i+o p*k]) (by
    simp [flags,h.xz,h.yz,za.symm,zc.symm,zb.symm,zd.symm])).2.2.2
  have a₁ := j 1 0
  have a₂ := j 0 1
  simp only [project_one u,← h.root.2,Fin.sum_univ_four,e10,e20,e30,e21,e31,e32,e23,e13,
    e03,e12,e02,e01] at a₁ a₂
  simp at a₁ a₂
  have nz : (g x.1).val 0 0 ≠ 0 := by
    intro e
    have ne := congrArg (fun m : Square D 4 ↦ m 0 0) (g x.1).val_inv
    simp [Matrix.mul_apply,Fin.sum_univ_four,e,e01,e02,e03] at ne
  have w := a₂.2
  rw [a₁.2,← a₂.1,a₁.1,mul_comm (o q)] at w
  exact nepq (o.injective (mul_left_cancel₀ nz w))

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
