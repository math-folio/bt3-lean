module

public import LiftingProblem.BT3ConstantRetract

/-! # H. Direct summands of constant tuples over one and two rational variables

Induct first on the size of the summand. In the local case, induction on
the size of the constant tuple extracts a single local factor. This proves
the needed part of Krull–Schmidt directly for tuples of matrices. -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Matrix Module Block
universe u
variable {k K J m n l r : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq r]


omit [Fintype n] [DecidableEq n] in
theorem columns_change (P : Matrix n m K) (R : Matrix n l K)
    (bij : Function.Bijective (columns P R).mulVec)
    {U : Matrix m m K} {V : Matrix l l K} (u : IsUnit U) (v : IsUnit V) :
    Function.Bijective (columns (P * U) (R * V)).mulVec :=
  let f := fun x : m ⊕ l → K ↦ Sum.elim (U *ᵥ (x ∘ Sum.inl)) (V *ᵥ (x ∘ Sum.inr))
  have e : (columns (P * U) (R * V)).mulVec = (columns P R).mulVec ∘ f :=
    _root_.funext fun x ↦ by
      rw [Function.comp_apply,columns_vec,columns_vec,← mulVec_mulVec,← mulVec_mulVec]
      rfl
  have bf : Function.Bijective f :=
    ⟨fun x y h ↦
      have a : x ∘ Sum.inl = y ∘ Sum.inl :=
        mulVec_injective_iff_isUnit.mpr u (_root_.funext fun i ↦ congrFun h (.inl i))
      have b : x ∘ Sum.inr = y ∘ Sum.inr :=
        mulVec_injective_iff_isUnit.mpr v (_root_.funext fun i ↦ congrFun h (.inr i))
      _root_.funext (Sum.rec (fun i ↦ congrFun a i) (fun i ↦ congrFun b i)),
      fun x ↦
        let ⟨a,ha⟩ := mulVec_surjective_iff_isUnit.mpr u (x ∘ Sum.inl)
        let ⟨b,hb⟩ := mulVec_surjective_iff_isUnit.mpr v (x ∘ Sum.inr)
        ⟨Sum.elim a b,_root_.funext (Sum.rec
          (fun i ↦ congrFun ha i) (fun i ↦ congrFun hb i))⟩⟩
  e ▸ bij.comp bf

theorem Pieces.constant {M : J → Matrix n n K} {B : J → Matrix m m K}
    {C : J → Matrix l l K} (D : Pieces M B C) (h : ConstantTuple k B)
    (g : ConstantTuple k C) : ConstantTuple k M :=
  let ⟨U,X,hu,hx⟩ := h
  let ⟨V,Y,hv,hy⟩ := g
  constant_of_bijective (fun j ↦ fromBlocks (X j) 0 0 (Y j))
    (columns_change D.P D.R D.bij hu hv) (fun j ↦
      columns_constant _ _ _ _ _
        (by rw [← Matrix.mul_assoc,← D.hp,Matrix.mul_assoc,hx,Matrix.mul_assoc])
        (by rw [← Matrix.mul_assoc,← D.hr,Matrix.mul_assoc,hy,Matrix.mul_assoc]))

omit [DecidableEq m] in
theorem constant_of_retract {M : J → Matrix n n K} (pres : PreservesLocal k K)
    (C : J → Matrix m m k) (h : retract M (fun j ↦ (C j).map (algebraMap k K))) :
    ConstantTuple k M :=
  let p := fun d ↦ ∀ (r : Type u) [Fintype r] [DecidableEq r], Fintype.card r = d →
    ∀ B : J → Matrix r r K,
      retract B (fun j ↦ (C j).map (algebraMap k K)) → ConstantTuple k B
  have all (d : ℕ) : p d :=
    Nat.strongRecOn d fun _ ih _ _ _ e B hB ↦
      (em (LocalTuple B)).elim (fun loc ↦ constant_of_local pres loc C hB)
        fun hn ↦
          let ⟨l,s,_,_,_,_,D,E,⟨parts⟩⟩ := split_of_not_local hn
          have rd : retract D B := ⟨_,_,parts.qp,parts.hp,parts.hq⟩
          have re : retract E B := ⟨_,_,parts.sr,parts.hr,parts.hs⟩
          parts.constant (ih _ (parts.lt.trans_eq e) l rfl D (rd.trans hB))
            (ih _ (parts.lt'.trans_eq e) s rfl E (re.trans hB))
  all _ n rfl M h


theorem constant_tuple_of_not_escapes {M : J → Matrix n n K}
    (pres : PreservesLocal k K) (h : ¬ Escapes k M) : ConstantTuple k M :=
  Classical.byContradiction fun hn ↦ h fun _ _ C hr ↦ hn (constant_of_retract pres C hr)

variable {A : Type u} [Ring A] [Algebra k A] [Fintype J]

theorem constant_of_not_escapes (pres : PreservesLocal k K) (b : Basis J k A)
    (μ : A →ₐ[k] Matrix n n K) (h : ¬ Escapes k (fun i ↦ μ (b i))) :
    ∃ (P : Matrix n n K) (C : A → Matrix n n k), IsUnit P ∧
      ∀ a, μ a * P = P * (C a).map (algebraMap k K) :=
  let ⟨P,D,u,e⟩ := constant_tuple_of_not_escapes pres h
  let C := fun a ↦ ∑ j, b.repr a j • D j
  let f := (Algebra.ofId k K).mapMatrix (m := n)
  ⟨P,C,u,fun a ↦
    show μ a * P = P * f (C a) from
      calc
        _ = μ (∑ j, b.repr a j • b j) * P := by rw [b.sum_repr]
        _ = P * f (∑ j, b.repr a j • D j) := by
          simp only [_root_.map_sum,_root_.map_smul,Matrix.sum_mul,Matrix.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.smul_mul,Matrix.mul_smul,e]; rfl⟩

theorem constant_one (b : Basis J k A) (μ : A →ₐ[k] Matrix n n (RatFunc k))
    (h : ¬ Escapes k (fun i ↦ μ (b i))) :
    ∃ (P : Matrix n n (RatFunc k)) (C : A → Matrix n n k), IsUnit P ∧
      ∀ a, μ a * P = P * (C a).map (algebraMap k (RatFunc k)) :=
  constant_of_not_escapes (preserves_rat k) b μ h

theorem constant_two (b : Basis J k A) (μ : A →ₐ[k] Matrix n n (RatFunc (RatFunc k)))
    (h : ¬ Escapes k (fun i ↦ μ (b i))) :
    ∃ (P : Matrix n n (RatFunc (RatFunc k))) (C : A → Matrix n n k), IsUnit P ∧
      ∀ a, μ a * P = P * (C a).map (algebraMap k (RatFunc (RatFunc k))) :=
  constant_of_not_escapes (preserves_twice k) b μ h

end LiftingProblem.BT3.Parameter
