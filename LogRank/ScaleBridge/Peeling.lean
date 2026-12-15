module
public import LogRank.SongBridge.Strips

/-! A rectangle at a fixed global cost gives a reduction on every submatrix. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open Entropy Fractional PowersPeel Finset Matrix Real
open SongZhang.Bridge (strip_rank sign_rank Large)
open scoped Classical Matrix

variable {X Y : Type} {S : Finset X} {T : Finset Y} {g : Bool → ℝ}

def Boxes (R : ℕ) (A : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : Law X) (q : Law Y),
    M.rank ≤ R+1 → (∀ x y, (M x y)^2 = 1) → Large M p q A

private def chosen (S : Finset X) (P : S → Prop) := (univ.filter P).image (fun x : S => x.val)

private lemma from_uniform (S : Finset X) [Nonempty S] (P : S → Prop)
    {a : ℝ} (h : a ≤ (Law.uniform S).prob P) :
    chosen S P ⊆ S ∧ a * S.card ≤ ((chosen S P).card:ℝ) ∧
      ∀ x ∈ chosen S P, ∃ i : S, i.val = x ∧ P i := by
  have he (x) (hx : x ∈ chosen S P) : ∃ i : S, i.val = x ∧ P i := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    exact ⟨i,he,(mem_filter.mp hi).2⟩
  refine ⟨?_,?_,he⟩
  · intro x hx
    obtain ⟨i,rfl,_⟩ := he x hx
    exact i.property
  have hs : 0 < S.card := by rw [← Fintype.card_coe]; exact Fintype.card_pos
  rw [Law.prob_E,Law.uniform_E,Fintype.card_coe,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one] at h
  rw [chosen,card_image_of_injective _ Subtype.val_injective]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).mp h

lemma strips {A : ℝ} {R : ℕ} (hb : Boxes R A)
    (hg : Function.Injective g) (f : X → Y → Bool) (hs : S.Nonempty) (ht : T.Nonempty)
    (hm : rk g f S T ≤ R) :
    ∃ U ⊆ S, ∃ W ⊆ T,
      exp (-(A)) * S.card ≤ (U.card:ℝ) ∧
      exp (-(A)) * T.card ≤ (W.card:ℝ) ∧
      rk g f U T + rk g f S W ≤ rk g f S T + 1 := by
  have : Nonempty S := by obtain ⟨i,hi⟩ := hs; exact ⟨⟨i,hi⟩⟩
  have : Nonempty T := by obtain ⟨i,hi⟩ := ht; exact ⟨⟨i,hi⟩⟩
  let F (i : S) (j : T) := f i.val j.val
  let M := Matrix.of fun i j => LogRank.sign (F i j)
  have hr : M.rank ≤ R+1 := by
    have h := sign_rank hg F
    change M.rank ≤ rk g f S T + 1 at h
    omega
  have hsign (i j) : (M i j)^2 = 1 := by
    simp only [M,of_apply,LogRank.sign]
    split <;> norm_num
  obtain ⟨P,Q,s,hmono,hp,hq⟩ := hb M (Law.uniform S) (Law.uniform T) hr hsign
  obtain ⟨hu,hu',hU⟩ := from_uniform S _ hp
  obtain ⟨hw,hw',hW⟩ := from_uniform T _ hq
  refine ⟨_,hu,_,hw,hu',hw',?_⟩
  refine (strip_rank (Matrix.of fun x y => g (f x y)) hu hw
    (if s = 1 then g true else g false) ?_).trans (le_refl _)
  intro x hx y hy
  obtain ⟨i,rfl,hi⟩ := hU x hx
  obtain ⟨j,rfl,hj⟩ := hW y hy
  rw [← hmono i j hi hj]
  change g (F i j) = if LogRank.sign (F i j) = 1 then _ else _
  cases F i j <;> norm_num [LogRank.sign]


variable {R B : ℕ} {A : ℝ} {f : X → Y → Bool}

lemma stage {n : ℕ} (hb : Boxes R A) (hg : Function.Injective g)
    (hp : ∀ S T, rk g f S T ≤ R → rk g f S T ≤ 2^n → On f S T B)
    (hr : rk g f S T ≤ R) (hn : rk g f S T ≤ 2^(n+1)) :
    Ready f S T A B := by
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨U,hu,W,hw,he,he',htot⟩ := strips hb hg f hs ht hr
      rw [pow_succ] at hn
      by_cases h : rk g f U T ≤ 2^n
      · exact Or.inr (Or.inl ⟨U,hu,he,hp _ _ ((rk_mono hu Subset.rfl).trans hr) h⟩)
      · exact Or.inr (Or.inr ⟨W,hw,he',hp _ _ ((rk_mono Subset.rfl hw).trans hr) (by omega)⟩)
    exact Or.inl ⟨_,Protocol.leaf false B,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  exact Or.inl ⟨_,Protocol.leaf false B,fun x hx => (hs ⟨x,hx⟩).elim⟩

lemma stages (hb : Boxes R A) (hg : Function.Injective g)
    (n : ℕ) (hr : rk g f S T ≤ R) (hn : rk g f S T ≤ 2^n) :
    On f S T (2+n*bits R A) := by
  induction n generalizing S T with
  | zero =>
    rw [pow_zero] at hn
    exact (direct g hg f S T).mono (by omega)
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    obtain ⟨U,hu,W,hw,h₁,h₂,he⟩ := compress hg f S T
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hs := small_of_card A (h₁.trans hpow) (h₂.trans hpow)
    refine he _ (deletion ?_ hs).exchange
    intro P hp Q hq
    have hm : rk g f P Q ≤ rk g f S T := rk_mono (hp.trans hu) (hq.trans hw)
    exact stage hb hg (fun _ _ => ih) (hm.trans hr) (hm.trans hn)

theorem protocol [Fintype X] [Fintype Y] (hb : Boxes R A) (hg : Function.Injective g)
    (hR : 1 ≤ R) (ha : 0 ≤ A) (f : X → Y → Bool)
    (hr : (Matrix.of fun x y => g (f x y)).rank ≤ R) :
    ∃ d : ℕ, Protocol f d ∧ (d:ℝ) ≤
      100 * (1 + A + log (2*(R:ℝ))) * (1 + log (2*(R:ℝ))) := by
  have h : rk g f univ univ ≤ R := by rwa [rk,rankOn_univ]
  obtain ⟨F,hF,he⟩ := stages hb hg (Nat.clog 2 R) h
    (h.trans (Nat.le_pow_clog (by decide) R))
  have hh : F = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  refine ⟨_,hh ▸ hF,?_⟩
  push_cast
  exact iteration_cost hR ha

end LogRank.ScaleBridge
