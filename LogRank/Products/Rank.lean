module

public import LogRank.ProductSpec

/-!
# Rank of a product of interleaved inputs

The proof uses only row expansion and ordinary matrix multiplication.
Each additional pair of inputs costs two row expansions. This works over
a noncommutative group, with translations between arbitrary factors.
-/
@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace LogRank
namespace Products

variable {G X Y : Type} [Group G] [Fintype G]

/-- Choose a basis among the rows, retaining the corresponding group elements. -/
lemma row_expansion (f : G → Bool) :
    ∃ (a : Fin (productMatrix f).rank → G)
      (c : G → Fin (productMatrix f).rank → ℝ),
      ∀ x y : G, sign (f (x * y)) = ∑ i, c x i * sign (f (a i * y)) := by
  let M := productMatrix f
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' ℝ M.row
  let : Fintype ι := Fintype.ofInjective b hb
  have hc : Fintype.card ι = (productMatrix f).rank := by
    rw [rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  have hx (x : G) : M.row x ∈ Submodule.span ℝ (Set.range (M.row ∘ b)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose d hd using fun x => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hx x)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨b ∘ e, fun x => d x ∘ e, fun x y => ?_⟩
  rw [show (∑ i, (d x ∘ e) i * sign (f ((b ∘ e) i * y))) =
      ∑ i, d x i * sign (f (b i * y)) from
    e.sum_comp (fun i => d x i * sign (f (b i * y)))]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, row_apply,
    M, productMatrix, of_apply] using (congrFun (hd x) y).symm

lemma rank_pos (f : G → Bool) : 0 < (productMatrix f).rank := by
  obtain ⟨a, c, h⟩ := row_expansion f
  by_contra! he
  have : IsEmpty (Fin (productMatrix f).rank) :=
    ⟨fun i => Nat.not_lt_zero _ (i.isLt.trans_le he)⟩
  have h1 := h 1 1
  cases hbool : f (1 * 1) <;> simp only [hbool, sign, Fintype.sum_empty] at h1 <;>
    norm_num at h1

/-- Factorization as n products, one factor depending on each input. -/
def Separated (F : X → Y → ℝ) (n : ℕ) : Prop :=
  ∃ (U : X → Fin n → ℝ) (V : Y → Fin n → ℝ), ∀ x y, F x y = ∑ i, U x i * V y i

lemma separated_of {ι : Type} [Fintype ι] {n : ℕ} {F : X → Y → ℝ}
    (hc : Fintype.card ι = n) (U : X → ι → ℝ) (V : Y → ι → ℝ)
    (h : ∀ x y, F x y = ∑ i, U x i * V y i) : Separated F n := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun x => U x ∘ e, fun y => V y ∘ e, fun x y => ?_⟩
  exact (h x y).trans (e.sum_comp (fun i => U x i * V y i)).symm

lemma Separated.rank_le [Fintype Y] {M : Matrix X Y ℝ} {n : ℕ}
    (h : Separated M n) : M.rank ≤ n := by
  obtain ⟨U, V, h⟩ := h
  have hM : M = Matrix.of U * Matrix.of (fun i y => V y i) := by
    ext x y
    rw [Matrix.mul_apply]
    exact h x y
  rw [hM]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin n).le)

def interleave (L : List ((X → G) × (Y → G))) (x : X) (y : Y) : G :=
  (L.map fun p => p.1 x * p.2 y).prod

lemma separated_interleave (f : G → Bool) (L : List ((X → G) × (Y → G)))
    (tail : X → Y → G) {n : ℕ}
    (h : ∀ b, Separated (fun x y => sign (f (b * tail x y))) n) :
    ∀ b, Separated (fun x y => sign (f (b * interleave L x y * tail x y)))
      ((productMatrix f).rank ^ (2 * L.length) * n) := by
  obtain ⟨a, c, hrow⟩ := row_expansion f
  induction L with
  | nil => simpa [interleave] using h
  | cons p L ih =>
    intro b
    let r := (productMatrix f).rank
    let k := r ^ (2 * L.length) * n
    unfold Separated at ih
    choose U V huv using ih
    dsimp only at huv
    refine separated_of (ι := Fin r × Fin r × Fin k) ?_
      (fun x i => c (b * p.1 x) i.1 * U (a i.2.1) x i.2.2)
      (fun y i => c (a i.1 * p.2 y) i.2.1 * V (a i.2.1) y i.2.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, List.length_cons, mul_add, mul_one,
        pow_add, pow_two, k, r]
      ring
    intro x y
    simp only [Fintype.sum_prod_type]
    have hlo : interleave (p :: L) x y = p.1 x * p.2 y * interleave L x y := by
      simp [interleave]
    rw [hlo, show b * (p.1 x * p.2 y * interleave L x y) * tail x y =
        b * p.1 x * (p.2 y * (interleave L x y * tail x y)) by simp only [mul_assoc],
      hrow (b * p.1 x)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (a i), hrow (a i * p.2 y), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc (a j), huv, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    ring

variable {T : Type} [Group T] {l m : ℕ}

def word (A : Fin l → T →* G) (t : T) : G :=
  (List.ofFn fun i => A i t).prod

lemma separated_word (f : G → Bool) (A : Fin l → T →* G)
    (tail : T → T → G) {n : ℕ}
    (h : ∀ b, Separated (fun x y => sign (f (b * tail x y))) n) :
    ∀ b, Separated (fun x y => sign (f (b * word A (x * y) * tail x y)))
      ((productMatrix f).rank ^ (2 * l) * n) := by
  let L := List.ofFn fun i => ((A i : T → G), (A i : T → G))
  simpa only [L, interleave, List.map_ofFn, Function.comp_def, word, map_mul,
    List.length_ofFn] using separated_interleave f L tail h

def pullback (f : G → Bool) (u v : G) (A : Fin l → T →* G) (B : Fin m → T →* G)
    (x : T) : Bool :=
  f (u * word A x * (v * word B x))

/-- Each translation matrix of the pullback is bounded by the original rank
to twice the number of coordinates, even for noncommuting subgroups. -/
theorem rank_pullback [Fintype T] (f : G → Bool) (u v : G)
    (A : Fin l → T →* G) (B : Fin m → T →* G) :
    (productMatrix (pullback f u v A B)).rank ≤ (productMatrix f).rank ^ (2 * (l + m)) := by
  have hc (b : G) : Separated (fun _ _ : T => sign (f (b * 1))) 1 := by
    exact ⟨fun _ _ => sign (f (b * 1)), fun _ _ => 1, fun _ _ => by simp⟩
  have hB (b : G) : Separated (fun x y => sign (f (b * (v * word B (x * y)))))
      ((productMatrix f).rank ^ (2 * m)) := by
    simpa only [mul_one, mul_assoc] using
      separated_word f B (fun _ _ => 1) hc (b * v)
  rw [mul_add, pow_add]
  exact Separated.rank_le (separated_word f A (fun x y => v * word B (x * y)) hB u)

end Products
end LogRank
