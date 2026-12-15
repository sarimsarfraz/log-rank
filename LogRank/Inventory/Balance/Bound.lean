module

public import LogRank.Inventory.Balance.Fiber

/-! The finite fourth moment and the total cost of the exceptional pairs
give a dimension-independent lower bound for the coefficient norm of
a square. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {V I Γ : Type} [DecidableEq V] {d : ℕ}
  [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

def squareNorm (S : Finset I) (k : I → Γ) (a : I → ℂ) : ℝ :=
  ∑ z, ‖∑ i ∈ S ×ˢ S with k i.1 + k i.2 = z, a i.1 * a i.2‖

lemma squareNorm_nonneg (S : Finset I) (k : I → Γ) (a : I → ℂ) :
    0 ≤ squareNorm S k a := sum_nonneg fun _ _ => norm_nonneg _

lemma squareNorm_smul (S : Finset I) (k : I → Γ) (a : I → ℂ) (r : ℝ) :
    squareNorm S k (fun i => r • a i) = r ^ 2 * squareNorm S k a := by
  unfold squareNorm
  have he (i j : I) : (r • a i) * (r • a j) = (r^2) • (a i * a j) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  simp only [he, ← smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), mul_sum]

namespace System

variable {X : System I V d} {t : Weights V} {a : I → ℂ} {k : I → Γ}

lemma Balanced.fourth (h : X.Balanced t) (hk : X.Grading k)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) :
    X.Z t ^ 2 ≤ 2 * (2 : ℝ) ^ (2*d) * (X.Z t * squareNorm X.S k a + X.badMass t (X.q t)) := by
  have hm := Inventory.fourth_moment X.S k hk.inj (X.rescaled t a)
  rw [sum_congr rfl (fun i hi => rescaled_norm (ha i hi) t)] at hm
  refine hm.trans ((sum_le_sum fun z _ => h.compare hk ha z).trans_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  unfold fiber
  rw [sum_fiberwise, badMass, squareNorm]

lemma Balanced.energy_le (h : X.Balanced t) (hd : 1 ≤ d) (hk : X.Grading k)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) :
    X.Z t ≤ 4 * (2 : ℝ) ^ (2*d) * squareNorm X.S k a := by
  apply le_of_mul_le_mul_left _ h.covers.Z_pos
  linarith only [h.fourth hk ha, h.bad_q hd]

theorem normalized (X : System I V d) (hd : 1 ≤ d) (hk : X.Grading k)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) :
    1 ≤ (2 : ℝ) ^ (40*d^2) * squareNorm X.S k a := by
  obtain ⟨t, h⟩ := X.balance hd
  have h₁ := h.covers.lower_of_mass hd h.mass
  have h₂ := mul_le_mul_of_nonneg_right (h.energy_le hd hk ha)
    (show (0 : ℝ) ≤ 2 ^ (27*d^2) by positivity)
  refine (h₁.trans h₂).trans ?_
  rw [mul_right_comm _ (squareNorm _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (squareNorm_nonneg _ _ _)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  have h₃ : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hd
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end System

/-- A monomial is encoded by a multiset of variables and by a key in a
finite abelian group. The key must be injective, and equality of key
sums must imply equality of monomial products on the specified family. -/
theorem coefficient_bound (d : ℕ) (hd : 1 ≤ d) (S : Finset I) (e : I → Multiset V)
    (k : I → Γ) (a : I → ℂ)
    (he : Function.Injective e) (hk : Function.Injective k)
    (hs : ∀ i ∈ S, (e i).card ≤ d)
    (hp : ∀ i ∈ S ×ˢ S, ∀ j ∈ S ×ˢ S, k i.1 + k i.2 = k j.1 + k j.2 →
      e i.1 + e i.2 = e j.1 + e j.2) :
    (∑ i ∈ S, ‖a i‖) ^ 2 ≤ (2 : ℝ) ^ (40*d^2) * squareNorm S k a := by
  let c := ∑ i ∈ S, ‖a i‖
  change c ^ 2 ≤ _
  have hc : 0 ≤ c := sum_nonneg fun _ _ => norm_nonneg _
  rcases hc.eq_or_lt with hz|hc'
  · rw [← hz, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (squareNorm_nonneg _ _ _)
  let b := fun i => c⁻¹ • a i
  have hb : ∑ i ∈ S, ‖b i‖ = 1 := by
    simp only [b, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc), ← mul_sum]
    exact inv_mul_cancel₀ hc'.ne'
  let X : System I V d := ⟨S, e, fun i => ‖b i‖, fun _ _ => norm_nonneg _, hb, he, hs⟩
  have h : 1 ≤ (2 : ℝ) ^ (40*d^2) * squareNorm S k b :=
    X.normalized hd (k := k) (a := b) ⟨hk, hp⟩ (fun _ _ => rfl)
  unfold b at h
  rw [squareNorm_smul, inv_pow, mul_left_comm, ← div_eq_inv_mul,
    le_div_iff₀ (sq_pos_of_pos hc'), one_mul] at h
  exact h

end LogRank.Balance
