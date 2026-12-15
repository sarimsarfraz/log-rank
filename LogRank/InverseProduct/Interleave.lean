module
public import LogRank.InverseProduct.Spec
public import LogRank.Products.Protocol

/-! Three row expansions suffice for the auxiliary full group matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] [Fintype S]


open Matrix

/-- Version of Products.row_expansion with no use of inverses or a unit. -/
lemma encoded_expansion (v : Bool → ℝ) (f : S → Bool) :
    ∃ (a : Fin (encoded v f).rank → S)
      (c : S → Fin (encoded v f).rank → ℝ),
      ∀ x y : S, v (f (x * y)) = ∑ i, c x i * v (f (a i * y)) := by
  let M := encoded v f
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' ℝ M.row
  let : Fintype ι := Fintype.ofInjective b hb
  have hc : Fintype.card ι = (encoded v f).rank := by
    rw [rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  have hx (x : S) : M.row x ∈ Submodule.span ℝ (Set.range (M.row ∘ b)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose d hd using fun x => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hx x)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨b ∘ e, fun x => d x ∘ e, fun x y => ?_⟩
  rw [show (∑ i, (d x ∘ e) i * v (f ((b ∘ e) i * y))) =
      ∑ i, d x i * v (f (b i * y)) from
    e.sum_comp (fun i => d x i * v (f (b i * y)))]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, row_apply,
    M, encoded, of_apply] using (congrFun (hd x) y).symm

theorem crossed_rank {X Y : Type} [Fintype Y] (v : Bool → ℝ)
    (f : S → Bool) (a c : X → S) (b d : Y → S) :
    (Matrix.of fun x y => v (f (a x * (b y * (c x * d y))))).rank ≤
      (encoded v f).rank ^ 3 := by
  obtain ⟨z,w,hw⟩ := encoded_expansion v f
  let r := (encoded v f).rank
  apply Products.Separated.rank_le
  refine Products.separated_of (ι := Fin r × Fin r × Fin r)
    (by simp [r,pow_succ,mul_assoc])
    (fun x i => w (a x) i.1 * w (z i.2.1 * c x) i.2.2)
    (fun y i => w (z i.1 * b y) i.2.1 * v (f (z i.2.2 * d y))) ?_
  intro x y
  rw [Matrix.of_apply,hw,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (z i),hw,mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (z j),hw,mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => by ring

variable [StarMul S] [IsInverse S] {e : Idem S}

def localFn (f : S → Bool) (u c w : S) (z : MaxGroup e × MaxGroup e) : Bool :=
  f (u * z.1.val * c * z.2.val * w)

theorem encoded_local_rank (v : Bool → ℝ) (f : S → Bool) (u c w : S) :
    (encoded v (localFn (e := e) f u c w)).rank ≤ (encoded v f).rank^3 := by
  let Z := MaxGroup e × MaxGroup e
  have h := crossed_rank v f (fun x : Z => u*x.1.val) (fun x : Z => x.2.val)
    (fun y : Z => y.1.val*c) (fun y : Z => y.2.val*w)
  simpa only [encoded,localFn,Prod.fst_mul,Prod.snd_mul,MaxGroup.mul_val,mul_assoc]
    using h

theorem local_rank (f : S → Bool) (u c w : S) :
    (productMatrix (localFn (e := e) f u c w)).rank ≤ (table f).rank^3 :=
  encoded_local_rank sign f u c w

theorem point_of_encoded {C : ℕ} (v : Bool → ℝ) (f : S → Bool)
    (h : ∀ (e : Idem S) (φ : MaxGroup e × MaxGroup e → Bool),
      (encoded v φ).rank ≤ (encoded v f).rank^3 → Protocol (fun x y => φ (x*y)) C) :
    PointBudget f C := by
  intro e c u w
  have ht := h e (localFn f u c.val w) (encoded_local_rank v f u c.val w)
  simpa only [localFn,Prod.fst_mul,Prod.snd_mul,mul_one,one_mul] using
    ht.precomp (fun x => (x,1)) (fun y => (1,y))

lemma GroupBudget.point {C R : ℕ} (h : GroupBudget S (R^3) C)
    (f : S → Bool) (hr : (table f).rank ≤ R) : PointBudget f C :=
  point_of_encoded sign f fun e φ hp => h e φ (hp.trans (Nat.pow_le_pow_left hr _))

end LogRank.InverseProduct
