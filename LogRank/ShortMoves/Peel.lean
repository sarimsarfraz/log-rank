module
public import LogRank.ShortMoves.Spec
public import LogRank.SongBridge.Strips

/-! Binary protocols from large constant rectangles on every submatrix. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real Matrix Fractional PowersPeel

variable {X Y Z : Type}
  {f : X → Y → Bool} {g : Bool → ℝ} {S : Finset X} {T : Finset Y} {R d : ℕ} {A : ℝ}

/-- Large monochromatic rectangles for every pair of nonempty public domains. -/
def Boxes (M : X → Y → Z) (A : ℝ) : Prop :=
  ∀ S : Finset X, ∀ T : Finset Y, S.Nonempty → T.Nonempty →
    ∃ U ⊆ S, ∃ W ⊆ T, exp (-A)*S.card ≤ (U.card:ℝ) ∧ exp (-A)*T.card ≤ (W.card:ℝ) ∧
      ∃ z, ∀ x ∈ U, ∀ y ∈ W, M x y = z

lemma Boxes.map {M : X → Y → Z} (h : Boxes M A) {Z' : Type} (F : Z → Z') :
    Boxes (fun x y => F (M x y)) A := by
  intro S T hs ht
  obtain ⟨U,hu,W,hw,hU,hW,z,hz⟩ := h S T hs ht
  exact ⟨U,hu,W,hw,hU,hW,F z,fun x hx y hy => congrArg F (hz x hx y hy)⟩

lemma step (h : Boxes f A) (hm : rk g f S T ≤ 2*d+1)
    (hp : ∀ U ⊆ S, ∀ W ⊆ T, rk g f U W ≤ d+1 → On f U W R) :
    Ready f S T A R := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · exact Or.inl ⟨_,Protocol.leaf false R,fun x hx => by simp [hs] at hx⟩
  rcases T.eq_empty_or_nonempty with ht|ht
  · exact Or.inl ⟨_,Protocol.leaf false R,fun x hx y hy => by simp [ht] at hy⟩
  obtain ⟨U,hu,W,hw,hU,hW,z,hz⟩ := h S T hs ht
  have he : rk g f U T + rk g f S W ≤ rk g f S T + 1 :=
    SongZhang.Bridge.strip_rank (Matrix.of fun x y => g (f x y)) hu hw (g z)
      (fun x hx y hy => congrArg g (hz x hx y hy))
  by_cases hl : rk g f U T ≤ d+1
  · exact Or.inr (Or.inl ⟨U,hu,hU,hp U hu T Subset.rfl hl⟩)
  exact Or.inr (Or.inr ⟨W,hw,hW,hp S Subset.rfl W hw (by omega)⟩)

lemma iterations (h : Boxes f A) (hg : Function.Injective g)
    (hm : rk g f S T ≤ R) (hn : rk g f S T ≤ 2^d+1) :
    On f S T (3+d*bits R A) := by
  induction d generalizing S T with
  | zero =>
    rw [pow_zero] at hn
    exact (direct g hg f S T).mono (by omega)
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    obtain ⟨U,hu,W,hw,h₁,h₂,he⟩ := compress hg f S T
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hs := small_of_card A (h₁.trans hh) (h₂.trans hh)
    refine he _ (deletion ?_ hs).exchange
    intro U' hu' W' hw'
    rw [pow_succ'] at hn
    -- Use the global rank bound only for rectangles inside S × T.
    have hm' := (rk_mono (hu'.trans hu) (hw'.trans hw)).trans hn
    apply step h hm'
    intro V hv Z hz hvz
    exact ih ((rk_mono ((hv.trans hu').trans hu) ((hz.trans hw').trans hw)).trans hm) hvz

def peelBudget (A : ℝ) (R : ℕ) := 3 + Nat.clog 2 R * bits R A

theorem box_protocol [Fintype X] [Fintype Y] (h : Boxes f A) (hg : Function.Injective g)
    (hm : (Matrix.of fun x y => g (f x y)).rank ≤ R) : Protocol f (peelBudget A R) := by
  have he : rk g f univ univ ≤ R := by rw [rk,rankOn_univ]; exact hm
  obtain ⟨F,hp,he'⟩ := iterations h hg he
    ((he.trans (Nat.le_pow_clog (by decide) R)).trans (Nat.le_succ _))
  have hh : F = f := funext fun x => funext fun y => he' _ (mem_univ _) _ (mem_univ _)
  exact hh ▸ hp

theorem peel_bound (ha : 0 ≤ A) (hr : 1 ≤ R) :
    (peelBudget A R:ℝ) ≤ 200 * (1+A+log (2*(R:ℝ))) * (1+log (2*(R:ℝ))) := by
  have hl : 0 ≤ log (2*(R:ℝ)) :=
    log_nonneg (by linarith [Nat.one_le_cast (α := ℝ) |>.mpr hr])
  have hv := one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ 1+A+log (2*(R:ℝ))) (by linarith : 1 ≤ 1+log (2*(R:ℝ)))
  unfold peelBudget
  push_cast
  linarith only [iteration_cost hr ha,hv]

end LogRank.ShortMoves
