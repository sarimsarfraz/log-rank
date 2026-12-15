module
public import LogRank.Rank

/-!
# Low-rank expansions of the level sets of a finite matrix

A rank-r matrix is a sum of r separated terms. Entrywise products
multiply the length of such expansions. Lagrange interpolation therefore
gives a bound using only the original rank and the number of values.
-/
@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Finset Matrix
open scoped Classical

variable {X Y : Type} {K : Type*} [Field K]

def Factors (f : X → Y → K) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
    ∃ (A : I → X → K) (B : I → Y → K), ∀ x y, f x y = ∑ i, A i x * B i y

variable {n m : ℕ} {f g : X → Y → K}

lemma Factors.full [Fintype X] [Fintype Y] (f : X → Y → K) :
    Factors f (Matrix.of f).rank := by
  let M := Matrix.of f
  obtain ⟨I,b,hb,hspan,hli⟩ := exists_linearIndependent' K M.row
  let : Fintype I := Fintype.ofInjective b hb
  have hc : Fintype.card I = M.rank := by
    rw [rank_eq_finrank_span_row,← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  have hx (x : X) : M.row x ∈ Submodule.span K (Set.range (M.row ∘ b)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose d hd using fun x => (Submodule.mem_span_range_iff_exists_fun K).mp (hx x)
  refine ⟨I,inferInstance,hc.le,fun i x => d x i,fun i => f (b i),fun x y => ?_⟩
  simpa only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    row_apply,of_apply] using (congrFun (hd x) y).symm

lemma Factors.rank_le [Fintype Y] (h : Factors f n) : (Matrix.of f).rank ≤ n := by
  obtain ⟨I,_,hi,A,B,he⟩ := h
  have hm : Matrix.of f = Matrix.of (fun x i => A i x) * Matrix.of B := by
    ext x y
    rw [Matrix.mul_apply]
    exact he x y
  rw [hm]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans hi)

lemma Factors.const (z : K) : Factors (fun (_ : X) (_ : Y) => z) 1 :=
  ⟨Unit,inferInstance,by simp,fun _ _ => z,fun _ _ => 1,fun _ _ => by simp⟩

lemma Factors.add (hf : Factors f n) (hg : Factors g m) :
    Factors (fun x y => f x y + g x y) (n+m) := by
  obtain ⟨I,_,hi,A,B,he⟩ := hf
  obtain ⟨J,_,hj,C,D,hg⟩ := hg
  exact ⟨I ⊕ J,inferInstance,by rw [Fintype.card_sum]; omega,
    Sum.elim A C,Sum.elim B D,fun x y => by simp [he,hg,Fintype.sum_sum_type]⟩

lemma Factors.scale (hf : Factors f n) (z : K) :
    Factors (fun x y => z * f x y) n := by
  obtain ⟨I,_,hi,A,B,he⟩ := hf
  exact ⟨I,inferInstance,hi,fun i x => z * A i x,B,fun x y => by simp_rw [he,mul_sum,mul_assoc]⟩

lemma Factors.mul (hf : Factors f n) (hg : Factors g m) :
    Factors (fun x y => f x y * g x y) (n*m) := by
  obtain ⟨I,_,hi,A,B,he⟩ := hf
  obtain ⟨J,_,hj,C,D,hg⟩ := hg
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj,
    fun p x => A p.1 x * C p.2 x,fun p y => B p.1 y * D p.2 y,fun x y => ?_⟩
  simp only
  rw [he,hg,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma Factors.interpolate (hf : Factors f n) (v : K) (S : Finset K) :
    Factors (fun x y => ∏ z ∈ S, (v-z)⁻¹ * (f x y - z)) ((n+1)^S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Factors.const (X := X) (Y := Y) (1:K))
  | @insert z S hz ih =>
    simp_rw [prod_insert hz,card_insert_of_notMem hz,pow_succ',sub_eq_add_neg (f _ _) z]
    exact (((hf.add (Factors.const (-z))).scale ((v-z)⁻¹)).mul ih)

/-- The binary level tests have ordinary real sign rank, including for
a complex-valued input matrix. -/
theorem level_rank [Fintype X] (f : X → X → ℂ) (S : Finset ℂ)
    (hs : ∀ x y, f x y ∈ S) (v : ℂ) :
    (Matrix.of fun x y => sign (decide (f x y = v))).rank ≤
      ((Matrix.of f).rank + 1)^S.card + 1 := by
  let T := S.erase v
  have h := ((((Factors.full f).interpolate v T).scale 2).add (Factors.const (-1))).rank_le
  let M := Matrix.of fun x y => sign (decide (f x y = v))
  have he : Complex.ofRealHom.mapMatrix M =
      Matrix.of fun x y => 2 * (∏ z ∈ T, (v-z)⁻¹ * (f x y - z)) + (-1) := by
    ext x y
    change (sign (decide (f x y = v)) : ℂ) = _
    rw [of_apply]
    by_cases he : f x y = v
    · have hone : (∏ z ∈ T, (v-z)⁻¹ * (f x y - z)) = 1 := by
        refine prod_eq_one fun z hz => ?_
        rw [he]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1))
      rw [hone]
      norm_num [sign,he]
    have hm : f x y ∈ T := mem_erase.mpr ⟨he,hs x y⟩
    rw [prod_eq_zero hm (by simp)]
    norm_num [sign,he]
  rw [← rank_complexify M,he]
  exact h.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) card_erase_le) _)

end LogRank.TwoThirds
