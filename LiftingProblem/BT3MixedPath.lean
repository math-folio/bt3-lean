module
public import LiftingProblem.BT3MixedCycle

/-! # B2. Four spare stages along paths -/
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

variable {a b c d : Rows n}

def lines (a b c d : Rows n) (t : D) : Submodule D (Vectors D n 2) where
  carrier := {x | x a 1 = 0 ∧ x b 0 = 0 ∧ x c 1 = x c 0 ∧ x d 1 = t * x d 0}
  zero_mem' := ⟨rfl,rfl,rfl,(mul_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨u,v,w,z⟩ ⟨i,j,k,l⟩
    simp only [Set.mem_ofPred_eq,Pi.add_apply,u,v,w,z,i,j,k,l,mul_add,add_zero,and_self]
  smul_mem' := by
    rintro s x ⟨u,v,w,z⟩
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,u,v,w,z,mul_zero,mul_left_comm s t,and_self]

theorem Test.no_path [Infinite D] (t : Test D r) (l : Links r E)
    (ha : Avoid E a) (hb : Avoid E b) (hc : Avoid E c) (hd : Avoid E d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (u : Tied.{u} E a.1 b.1) (w : Tied.{u} E a.1 c.1) (z : Tied.{u} E a.1 d.1) : False := by
  classical
  let y := Infinite.natEmbedding D
  obtain ⟨p,q,n,g,R,e,h,_,f⟩ := t.links l (fun i ↦ lines a b c d (y i)) (by
    intro p x v
    exact ⟨by rw [v _ ha]; rfl,by rw [v _ hb]; rfl,by rw [v _ hc]; rfl,by rw [v _ hd]; simp⟩)
  have one (s : Rows _) (v : Fin 2 → D) (i : Fin 2) :
      applyBlocks R (Pi.single s v) s i = (g s.1).val i 0 * v 0 + (g s.1).val i 1 * v 1 := by
    rw [project _ _ _ _ (fun j b ↦ Or.inr (Pi.single_eq_of_ne b _)),h,Fin.sum_univ_two,
      Pi.single_eq_same]
  have keep (s : Rows _) (o : Avoid E s) (v : Fin 2 → D) (m : Pi.single s v ∈ lines a b c d (y p)) :
      applyBlocks R (Pi.single s v) ∈ lines a b c d (y q) :=
    f _ m (fun i h ↦ Pi.single_eq_of_ne (fun e : i = s ↦ h (e.symm ▸ o)) _)
  have m := (keep a ha ![1,0] (by
    simp [lines,ab.symm,ac.symm,ad.symm])).1
  have k := (keep b hb ![0,1] (by
    simp [lines,ab,bc.symm,bd.symm])).2.1
  have i := (keep c hc ![1,1] (by
    simp [lines,ac,bc,cd.symm])).2.2.1
  have j := (keep d hd ![1,y p] (by
    simp [lines,ad,bd,cd])).2.2.2
  rw [one] at m k
  rw [one,one] at i j
  simp [← u g e] at m k
  simp [← w g e,← z g e,m,k] at i j
  have nz : (g a.1).val 0 0 ≠ 0 := by
    intro bad
    apply (g a.1).ne_zero
    ext r s
    fin_cases r <;> fin_cases s
    · exact bad
    · exact k
    · exact m
    exact i.trans bad
  rw [i,mul_comm (y q)] at j
  exact n (y.injective (mul_left_cancel₀ nz j))

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
