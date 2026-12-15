module
public import LogRank.Flat.Corollaries

/-!
# Transfer any nondecreasing addition protocol bound to partial sums

After endpoint messages, every branch reduces to a single finite
abelian addition matrix of rank at most the original real rank.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Real
open scoped Classical

structure AdditionBudget (B : ℕ → ℝ) : Prop where
  mono : Monotone B
  nonneg : ∀ r, 0 ≤ B r
  bound : ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
    ∃ k : ℕ, Protocol (fun x y => f (x + y)) k ∧ (k:ℝ) ≤ B (additionMatrix f).rank

def boxCost (B : ℕ → ℝ) (C d r : ℕ) : ℝ :=
  (100 + 4 * (C:ℝ)) * d * log (2 * (r:ℝ)) + B r

theorem addition_budget_of_stretched (h : AbelianStretched) :
    AdditionBudget (fun r => 2 * stretchedCost r) := by
  refine ⟨fun _ _ h => mul_le_mul_of_nonneg_left (stretchedCost_mono h) (by norm_num),
    fun _ => mul_nonneg (by norm_num) (stretchedCost_pos _).le,?_⟩
  intro G _ _ f
  obtain ⟨k,_,_,hp,hk⟩ := h G f
  exact ⟨_,hp,hk⟩

variable {B : ℕ → ℝ} {ι : Type} [Fintype ι] {n m : ι → ℕ} {C r : ℕ}

theorem branch_budget (ha : AdditionBudget B) (hr : 0 < r) (h : Admissible C r n m)
    (f : (ι → ℤ) → Bool) (hρ : (matrix n m f).rank ≤ r) (x₀ : Box n) (y₀ : Box m) :
    ∃ g : Box n → Box m → Bool, Protocol g ⌊B r⌋₊ ∧
      ∀ x y, messages C hr x = messages C hr x₀ → messages C hr y = messages C hr y₀ →
        g x y = f (point x + point y) := by
  obtain ⟨G,add,fin,φ,q,_,hq,he⟩ := interior_extension ι _ _ _ r
    ((rank_padded hr h f x₀ y₀).trans hρ) (wide_long r n m)
  obtain ⟨k,hp,hk⟩ := ha.bound G q
  have hkp := hp.mono (Nat.le_floor (hk.trans (ha.mono hq)))
  let u := position C r x₀ y₀
  let v := position C r y₀ x₀
  refine ⟨_,hkp.precomp (φ ∘ u) (φ ∘ v),fun x y hx hy => ?_⟩
  obtain ⟨a,ha⟩ := position_inside (y₀ := y₀) h hx
  obtain ⟨b,hb⟩ := position_inside (y₀ := x₀) h.flip hy
  have hab := he a.val a.property b.val b.property
  change q (φ (a.p + b.p)) = padded C r f x₀ y₀ (a.p + b.p) at hab
  rw [ha,hb,map_add,padded_position f hx hy] at hab
  exact hab

theorem box_budget_upper (ha : AdditionBudget B) (hr : 0 < r) (h : Admissible C r n m)
    (f : (ι → ℤ) → Bool) (hρ : (matrix n m f).rank ≤ r) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost B C (Fintype.card ι) r := by
  refine ⟨_,exchange (card_messages C hr) (messages C hr) (messages C hr)
    (fun x : Box n => fun y : Box m => f (point x + point y)) (branch_budget ha hr h f hρ),?_⟩
  rw [Nat.cast_add,Nat.cast_add,boxCost]
  linarith only [bits_le C (Fintype.card ι) hr,
    Nat.floor_le (ha.nonneg r)]

variable {f : (ι → ℤ) → Bool}

lemma zero_box_budget (ha : AdditionBudget B) (h : (matrix n m f).rank = 0) (C : ℕ) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost B C (Fintype.card ι) (matrix n m f).rank := by
  have he : (fun x : Box n => fun y : Box m => f (point x + point y)) = fun _ _ => false := by
    funext x y
    have h0 := Submodule.finrank_eq_zero.mp ((finrank_rows (matrix n m f)).trans h)
    have hv : (matrix n m f).row x ∈ rows (matrix n m f) := (row (matrix n m f) x).property
    rw [h0,Submodule.mem_bot] at hv
    have hz : sign (f (point x + point y)) = 0 := congrFun hv y
    have hs := sign_sq (f (point x + point y))
    rw [hz] at hs
    norm_num at hs
  refine ⟨0,he.symm ▸ Protocol.leaf false _,?_⟩
  simp only [h,boxCost,Nat.cast_zero,mul_zero,Real.log_zero,zero_add]
  exact ha.nonneg 0

theorem box_budget (ha : AdditionBudget B) (h : Admissible C (matrix n m f).rank n m) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost B C (Fintype.card ι) (matrix n m f).rank := by
  rcases Nat.eq_zero_or_pos (matrix n m f).rank with hr|hr
  · exact zero_box_budget ha hr C
  exact box_budget_upper ha hr h f le_rfl

theorem square_budget (ha : AdditionBudget B) (n : ι → ℕ) (f : (ι → ℤ) → Bool) :
    ∃ k : ℕ, Protocol (fun x y : Box n => f (point x + point y)) k ∧
      (k:ℝ) ≤ boxCost B 9 (Fintype.card ι) (matrix n n f).rank := by
  rcases Nat.eq_zero_or_pos (matrix n n f).rank with hr|hr
  · exact zero_box_budget ha hr 9
  apply box_budget ha
  intro i
  have hupper : width (matrix n n f).rank ≤ (2*(matrix n n f).rank)^9 := width_le 0 hr
  rcases le_total (width (matrix n n f).rank) (n i) with h|h
  · exact Or.inl ⟨h,h⟩
  exact Or.inr ⟨h.trans hupper,h.trans hupper⟩

end LogRank.Flat
