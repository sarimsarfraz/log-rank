module
public import LogRank.ScaleCuts.Pencils
public import LogRank.Heat.Posterior

/-! Greedy removal replaces minimax and the random choice of test vectors. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V : Type} {p : ℝ} {F : X → V → Prop} {P : V → Prop}

/-- Sufficient response to a uniform law on every remaining set of labels. -/
def Responds (P : V → Prop) (F : X → V → Prop) (p : ℝ) : Prop :=
  ∀ S : Finset X, ∀ [Nonempty S], ∃ v, P v ∧ p < (Law.uniform S).prob (fun x => F x.val v)

lemma keep_few (h : Responds P F p) (S : Finset X) (hs : S.Nonempty) :
    ∃ v, P v ∧ ((S.filter fun x => ¬ F x v).card:ℝ) ≤ S.card * exp (-p) := by
  have : Nonempty S := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
  obtain ⟨v,hv,hp⟩ := h S
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hsum : (∑ i : S, if F i.val v then (1:ℝ) else 0) =
      ((S.filter fun x => F x v).card:ℝ) := by
    rw [sum_coe_sort S (fun i => if F i v then (1:ℝ) else 0),← sum_filter,sum_const,
      nsmul_eq_mul,mul_one]
  rw [Law.prob_E,Law.uniform_E,Fintype.card_coe,hsum,lt_div_iff₀ hc] at hp
  have hh := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := S)
    (fun x => F x v))
  rw [Nat.cast_add] at hh
  exact ⟨v,hv,by linarith only [hh,hp,mul_le_mul_of_nonneg_left (add_one_le_exp (-p)) hc.le]⟩

theorem greedy (h : Responds P F p) (S : Finset X) (n : ℕ) :
    ∃ (T : Finset V) (E : Finset X), T.card ≤ n ∧ (∀ v ∈ T, P v) ∧
      (∀ x ∈ S, x ∉ E → ∃ v ∈ T, F x v) ∧ (E.card:ℝ) ≤ S.card * exp (-(n:ℝ)*p) := by
  induction n generalizing S with
  | zero => exact ⟨∅,S,by simp,by simp,fun _ hx hn => (hn hx).elim,by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      exact ⟨∅,∅,by simp,by simp,by simp,by simp⟩
    obtain ⟨v,hv,hc⟩ := keep_few h S hs
    obtain ⟨T,E,ht,hg,hf,he⟩ := ih (S.filter fun x => ¬ F x v)
    refine ⟨insert v T,E,(card_insert_le _ _).trans (by omega),?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact hv
      exact hg u hu
    · intro x hx hE
      by_cases h₀ : F x v
      · exact ⟨v,mem_insert_self _ _,h₀⟩
      obtain ⟨w,hw,hw'⟩ := hf x (mem_filter.mpr ⟨hx,h₀⟩) hE
      exact ⟨w,mem_insert_of_mem hw,hw'⟩
    · apply he.trans
      apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq
      rw [mul_assoc,← exp_add,Nat.cast_succ]
      ring_nf

theorem hitting (h : Responds P F p) (S : Finset X) (n : ℕ)
    (hn : (S.card:ℝ) < exp ((n:ℝ)*p)) :
    ∃ T : Finset V, T.card ≤ n ∧ (∀ v ∈ T, P v) ∧ ∀ x ∈ S, ∃ v ∈ T, F x v := by
  obtain ⟨T,E,ht,hg,hf,he⟩ := greedy h S n
  have h₀ := he.trans_lt (mul_lt_mul_of_pos_right hn (exp_pos _))
  rw [← exp_add,neg_mul,add_neg_cancel,exp_zero] at h₀
  have hz : E = ∅ := card_eq_zero.mp (Nat.cast_lt_one.mp h₀)
  exact ⟨T,ht,hg,fun x hx => hf x hx (by simp [hz])⟩

end LogRank.ScaleCuts
