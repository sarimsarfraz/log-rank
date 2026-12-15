module

public import LogRank.PowersComm.Rectangles

/-!
# Shared bit accounting for successive rank reductions
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

def height (R : ℕ) := log (2*(R:ℝ))

lemma height_half (h : 1 ≤ R) : 1/2 ≤ height R := by
  have hR : (1:ℝ) ≤ R := Nat.one_le_cast.mpr h
  exact le_trans (by linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)] :
    1/2 ≤ log 2) (log_le_log (by norm_num) (by linarith only [hR]))

lemma height_one (h : 2 ≤ R) : 1 ≤ height R := by
  have hR : (2:ℝ) ≤ R := by exact_mod_cast h
  have hh : log ((2:ℝ)^2) ≤ height R := log_le_log (by norm_num) (by linarith only [hR])
  rw [log_pow] at hh
  push_cast at hh
  linarith only [hh,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma height_mono (hs : 1 ≤ s) (h : s ≤ R) : height s ≤ height R :=
  log_le_log (by have hh : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs; positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))

lemma log_height (hs : 1 ≤ s) : log (s:ℝ) ≤ height s :=
  log_le_log (Nat.cast_pos.mpr hs) (by linarith only [Nat.cast_nonneg (α := ℝ) s])

lemma Terminal.mono (h : Terminal f S T A) (hab : A ≤ B) : Terminal f S T B := by
  obtain ⟨n,hn,hc⟩ := h
  exact ⟨n,hn,hc.trans hab⟩

lemma terminal_direct (hd : Direct) (hi : Function.Injective g)
    (hs : 2 ≤ rankOn (encoding g f) S T) (hc : log (rankOn (encoding g f) S T:ℝ) ≤ C) :
    Terminal f S T (exp (C + 1)) := by
  refine ⟨_,hd g hi f S T,?_⟩
  let s := rankOn (encoding g f) S T
  have hh : 1 ≤ s := Nat.le_trans (by decide) hs
  have hp : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr hh
  have hm := (log_le_iff_le_exp (zero_lt_one.trans_le hp)).mp hc
  change ((s+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one,exp_add]
  have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos C).le,hp,hm]

lemma cost_bound {E : ℝ} (hE : 1 ≤ E) (hL : 1 ≤ L) :
    100 * (1 + 100*E*L + L) * (1 + L) ≤ 10^5 * E * L^2 := by
  have h₁ : L ≤ E*L := le_mul_of_one_le_left (by linarith) hE
  have h₂ : 1 + 100*E*L + L ≤ 102*(E*L) := by linarith only [h₁,hL]
  calc
    _ ≤ 100*(102*(E*L))*(2*L) := by gcongr; linarith only [hL]
    _ = 20400*E*L^2 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma rank_on_le [Fintype Y] (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) :
    rankOn M S T ≤ M.rank := rank_submatrix_le _ _ _

lemma penalty_le {E : ℝ} (hs : 2 ≤ s) (hs' : s ≤ R) (he : exp U ≤ E) :
    penalty s U ≤ 100 * E * height R := by
  have hp : 1 ≤ s := Nat.le_trans (by decide) hs
  have hl : log (s:ℝ) ≤ height R := (log_height hp).trans (height_mono hp hs')
  have hn := log_nonneg (Nat.one_le_cast.mpr hp : (1:ℝ) ≤ s)
  have he' := (exp_pos _).trans_le he
  unfold penalty
  gcongr

theorem run [Fintype X] [Fintype Y] (it : Iterate)
    (hi : Function.Injective g) (hr : 2 ≤ (encoding g f).rank)
    {E : ℝ} (he : 1 ≤ E) (hb : 0 ≤ B)
    (hc : ∀ (S : Finset X) (T : Finset Y), 2 ≤ rankOn (encoding g f) S T →
      Terminal f S T B ∨ Drop (encoding g f) S T (100 * E * height (encoding g f).rank)) :
    ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ B + 10^5 * E * height (encoding g f).rank ^ 2 := by
  let R := (encoding g f).rank
  have hL : 1 ≤ height R := height_one hr
  obtain ⟨n,hn,hb'⟩ := it g hi f univ univ R (100*E*height R) ⌊B⌋₊
    (Nat.le_trans (by decide) hr) (rankOn_univ _).le (by positivity) (by
      intro S _ T _ hs
      rcases hc S T hs with ⟨k,hk,hc⟩|h|h
      · exact Or.inl (hk.mono (Nat.le_floor hc))
      · exact Or.inr (Or.inl h)
      obtain ⟨Z,hz,hm,hz'⟩ := h
      rw [rankOn_transpose,rankOn_transpose] at hz'
      exact Or.inr (Or.inr ⟨Z,hz,hm,hz'⟩))
  obtain ⟨u,hu,hf⟩ := hn
  have huf : u = f := funext fun x => funext fun y => hf x (mem_univ _) y (mem_univ _)
  rw [huf] at hu
  exact ⟨n,hu,hb'.trans (add_le_add (Nat.floor_le hb) (cost_bound he hL))⟩

end LogRank.Powers
