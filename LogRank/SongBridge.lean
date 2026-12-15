module
public import LogRank.SongBridge.Strips
public import LogRank.PowersSpec

/-!
# From prepared-coordinate rectangles to the cubic-root protocol bound

A constant corner gives a full strip of rank at most ⌊(R+1)/2⌋. The
deletion protocol charges each stage using its own rank, so the cost
decreases geometrically and the logarithmic exponent remains seven.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Fractional PowersPeel Finset Matrix Real
open scoped Classical Matrix

namespace Bridge

variable {X Y : Type} {S : Finset X} {T : Finset Y} {f : X → Y → Bool} {g : Bool → ℝ}
  {C : ℝ} {N R B : ℕ}

def constant (C : ℝ) (N : ℕ) := 128*((N:ℝ)+1) + 200*(192+C)

lemma constant_ge (hC : 0 ≤ C) (N : ℕ) : 1 ≤ constant C N := by
  unfold constant
  linarith [Nat.cast_nonneg (α := ℝ) N]

lemma base (hC : 0 ≤ C) (hr : 1 ≤ R) (hr' : R < N) :
    ((R+1:ℕ):ℝ) ≤ constant C N * scale R := by
  have hn : (R:ℝ) ≤ N := by exact_mod_cast hr'.le
  have hc : 128*((N:ℝ)+1) ≤ constant C N := by unfold constant; linarith
  rw [Nat.cast_succ]
  linarith only [hn,mul_le_mul_of_nonneg_right hc (scale_pos hr).le,
    mul_le_mul_of_nonneg_left (scale_ge hr) (show 0 ≤ (N:ℝ)+1 by positivity)]

lemma recursion (hC : 0 ≤ C) (hr : 3 ≤ R)
    (hb : (B:ℝ) ≤ constant C N * scale ((R+1)/2)) :
    ((B + bits R (C * scale R) : ℕ):ℝ) ≤ constant C N * scale R := by
  have hr' : 1 ≤ R := by omega
  have hs := scale_pos hr'
  have h₁ := bits_bound hr' (mul_nonneg hC hs.le)
  change _ ≤ 20*(1 + C * scale R + ell R) at h₁
  have h₂ : (bits R (C * scale R):ℝ) ≤ 20*(192+C)*scale R := by
    linarith only [h₁,scale_ge hr',scale_log hr']
  have h₃ := scale_step (m := (R+1)/2) hr (by omega) (by omega)
  have h₄ : 200*(192+C) ≤ constant C N := by unfold constant; exact le_add_of_nonneg_left (by positivity)
  have h₅ : 0 ≤ constant C N := by linarith [constant_ge hC N]
  rw [Nat.cast_add]
  linarith only [hb,h₂,mul_le_mul_of_nonneg_right h₄ hs.le,
    mul_le_mul_of_nonneg_left h₃ h₅]

lemma strip_ready (hb : Boxes C N) (hn : N ≤ R) (hr : 1 ≤ R) (hg : Function.Injective g)
    (hp : ∀ S T, rk g f S T ≤ (R+1)/2 → On f S T B) (hm : rk g f S T ≤ R) :
    Ready f S T (C * scale R) B := by
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨U,hu,W,hw,he,he',htot⟩ := strips hb hn hr hg f hs ht hm
      by_cases h : rk g f U T ≤ (R+1)/2
      · exact Or.inr (Or.inl ⟨U,hu,he,hp _ _ h⟩)
      · exact Or.inr (Or.inr ⟨W,hw,he',hp _ _ (by omega)⟩)
    exact Or.inl ⟨_,Protocol.leaf false B,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  exact Or.inl ⟨_,Protocol.leaf false B,fun x hx => (hs ⟨x,hx⟩).elim⟩

lemma protocols (hC : 0 ≤ C) (hN : 3 ≤ N) (hb : Boxes C N) (f : X → Y → Bool)
    (hg : Function.Injective g) (R : ℕ) (hr : 1 ≤ R) :
    ∃ B : ℕ, (B:ℝ) ≤ constant C N * scale R ∧ ∀ S T, rk g f S T ≤ R → On f S T B := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases h : R < N
    · refine ⟨R+1,base hC hr h,fun S T hm => ?_⟩
      exact (direct g hg f S T).mono (by omega)
    obtain ⟨B,hB,hp⟩ := ih ((R+1)/2) (by omega) (by omega)
    refine ⟨_,recursion hC (by omega : 3 ≤ R) hB,fun S T hm => ?_⟩
    obtain ⟨U,hu,W,hw,h₁,h₂,he⟩ := compress hg f S T
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hs := small_of_card (C * scale R) (h₁.trans hpow) (h₂.trans hpow)
    refine he _ (deletion ?_ hs).exchange
    exact fun _ h₃ _ h₄ => strip_ready hb (by omega) hr hg hp
      ((rk_mono (h₃.trans hu) (h₄.trans hw)).trans hm)

end Bridge

/-- The protocol bound holds for every injective real encoding of two values. -/
theorem bridge_arbitrary (hr : Regularization) (hc : Gram.Rectangles) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := (Matrix.of fun x y => g (f x y)).rank
      1 ≤ r → ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^(1/3:ℝ) * log (2*(r:ℝ))^7 := by
  obtain ⟨C,N,hC,hN,hb⟩ := Bridge.boxes hr hc
  refine ⟨Bridge.constant C N,Bridge.constant_ge hC N,?_⟩
  intro X Y _ _ g hg f r h
  obtain ⟨B,hB,hp⟩ := Bridge.protocols hC hN hb f hg r h
  obtain ⟨F,hF,he⟩ := hp univ univ (by rw [rk,rankOn_univ])
  have hh : F = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  refine ⟨B,hh ▸ hF,?_⟩
  rw [mul_assoc]
  exact hB

theorem bridge (hr : Regularization) (hc : Gram.Rectangles) : Powers.CubeRoot := by
  obtain ⟨C,hC,h⟩ := bridge_arbitrary hr hc
  exact ⟨C,hC,fun g hg _ f => h g hg f⟩

end LogRank.SongZhang
