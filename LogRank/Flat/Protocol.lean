module
public import LogRank.Flat.Padding
public import LogRank.Stretched.Sign.Covers

/-!
# The branch protocols and endpoint costs

The reduction to finite addition is entirely uniform in the finite
abelian bound. All branches can use the same padded communication cost.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Real
open scoped Classical

lemma exchange {X Y M : Type} [Fintype M] {b k : ℕ} (hcard : Fintype.card M ≤ 2^k)
    (u : X → M) (v : Y → M) (f : X → Y → Bool)
    (h : ∀ x₀ y₀, ∃ g : X → Y → Bool, Protocol g b ∧
      ∀ x y, u x = u x₀ → v y = v y₀ → g x y = f x y) :
    Protocol f (b + k + k) := by
  have he : Fintype.card M ≤ Fintype.card (Fin k → Bool) := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have aux (s t : Fin k → Bool) : ∃ g : X → Y → Bool, Protocol g b ∧
      ∀ x y, e (u x) = s → e (v y) = t → g x y = f x y := by
    by_cases ha : ∃ x₀ y₀, e (u x₀) = s ∧ e (v y₀) = t
    · obtain ⟨x₀,y₀,rfl,rfl⟩ := ha
      obtain ⟨g,hg,hxy⟩ := h x₀ y₀
      exact ⟨g,hg,fun x y hx hy => hxy x y (e.injective hx) (e.injective hy)⟩
    exact ⟨_,Protocol.leaf false _,fun x y hx hy => (ha ⟨x,y,hx,hy⟩).elim⟩
  choose g hg heq using aux
  have hp := Protocol.exchange (e ∘ u) (e ∘ v) g hg
  rw [show (fun x y => g ((e ∘ u) x) ((e ∘ v) y) x y) = f from
    funext fun x => funext fun y => heq _ _ x y rfl rfl] at hp
  exact hp

variable {ι : Type} [Fintype ι] {n m : ι → ℕ} {C r : ℕ}

def bits (C d r : ℕ) : ℕ := d * Nat.clog 2 ((2*r)^(C+10))

lemma card_messages (C : ℕ) (hr : 0 < r) :
    Fintype.card (ι → Fin (alphabet C r + 1)) ≤ 2 ^ bits C (Fintype.card ι) r := by
  have ha : alphabet C r + 1 ≤ (2*r)^(C+10) := by
    have hp : 0 < alphabet C r := by unfold alphabet; positivity
    rw [show C+10 = C+9+1 by omega,pow_succ]
    change alphabet C r + 1 ≤ alphabet C r * (2*r)
    exact (show alphabet C r + 1 ≤ alphabet C r * 2 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  rw [Fintype.card_fun,Fintype.card_fin,bits,mul_comm (Fintype.card ι),pow_mul]
  exact Nat.pow_le_pow_left (ha.trans (Nat.le_pow_clog (by decide) _)) _

lemma bits_le (C d : ℕ) (hr : 0 < r) :
    2 * (bits C d r:ℝ) ≤ (100 + 4 * (C:ℝ)) * d * log (2 * (r:ℝ)) := by
  have h1 : 1 < (2*r)^(C+10) := one_lt_pow₀ (by omega) (by omega)
  let b := Nat.clog 2 ((2*r)^(C+10))
  have h2 : 0 < b := Nat.clog_pos (by decide : 1 < 2) h1
  have h3 : (2:ℝ) ^ b.pred < (2*(r:ℝ))^(C+10) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
  have h4 := log_lt_log (by positivity) h3
  rw [log_pow, log_pow] at h4
  have hc : 1/2 ≤ log 2 := by simpa using log_size_lower (r := 1) (by decide)
  have hd : (b : ℝ) = b.pred + (1 : ℝ) := by
    exact_mod_cast (show b = b.pred + 1 from (Nat.succ_pred_eq_of_pos h2).symm)
  push_cast at h4
  have he : 2 * (b:ℝ) ≤ (100 + 4 * (C:ℝ)) * log (2 * (r:ℝ)) := by
    linarith only [hd,h4,log_size_lower hr,
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b.pred)]
  rw [bits,Nat.cast_mul]
  change 2 * ((d:ℝ) * b) ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

theorem branch (ha : AbelianStretched) (hr : 0 < r) (h : Admissible C r n m)
    (f : (ι → ℤ) → Bool) (hρ : (matrix n m f).rank ≤ r) (x₀ : Box n) (y₀ : Box m) :
    ∃ g : Box n → Box m → Bool, Protocol g ⌊2 * stretchedCost r⌋₊ ∧
      ∀ x y, messages C hr x = messages C hr x₀ → messages C hr y = messages C hr y₀ →
        g x y = f (point x + point y) := by
  obtain ⟨G,add,fin,φ,q,_,hq,he⟩ := interior_extension ι _ _ _ r
    ((rank_padded hr h f x₀ y₀).trans hρ) (wide_long r n m)
  obtain ⟨k,_,_,hp,hk⟩ := ha G q
  have hkp := hp.mono (Nat.le_floor (hk.trans
    (mul_le_mul_of_nonneg_left (stretchedCost_mono hq) (by norm_num))))
  let u := position C r x₀ y₀
  let v := position C r y₀ x₀
  refine ⟨_,hkp.precomp (φ ∘ u) (φ ∘ v),fun x y hx hy => ?_⟩
  obtain ⟨a,ha⟩ := position_inside (y₀ := y₀) h hx
  obtain ⟨b,hb⟩ := position_inside (y₀ := x₀) h.flip hy
  have hab := he a.val a.property b.val b.property
  change q (φ (a.p + b.p)) = padded C r f x₀ y₀ (a.p + b.p) at hab
  rw [ha,hb,map_add,padded_position f hx hy] at hab
  exact hab

theorem protocol_upper (ha : AbelianStretched) (hr : 0 < r) (h : Admissible C r n m)
    (f : (ι → ℤ) → Bool) (hρ : (matrix n m f).rank ≤ r) :
    ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
      (k:ℝ) ≤ cost C (Fintype.card ι) r := by
  refine ⟨_,exchange (card_messages C hr) (messages C hr) (messages C hr)
    (fun x : Box n => fun y : Box m => f (point x + point y)) (branch ha hr h f hρ),?_⟩
  rw [Nat.cast_add,Nat.cast_add,cost]
  linarith only [bits_le C (Fintype.card ι) hr,
    Nat.floor_le (by have := stretchedCost_pos r; positivity : 0 ≤ 2 * stretchedCost r)]

end LogRank.Flat
