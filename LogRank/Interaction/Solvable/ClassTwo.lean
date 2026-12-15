module
public import LogRank.Interaction.Solvable.Radical
public import LogRank.UnitaryBasis

/-!
# Bounding a faithful class-two group from its center

Track subgroups H, K such that all commutators against H lie in K.
Cut H by the radical of a constituent detecting a nonidentity element
of K and cut K by the kernel. Each step at least halves K and loses
at most a squared dimension in H. Start at the full group and its center.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Finset Subgroup Real
open scoped Classical commutatorElement

lemma half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have hi := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at hi
  linarith

lemma log_mono_nat {n k : ℕ} (hn : 0 < n) (h : n ≤ k) :
    log (n:ℝ) ≤ log (k:ℝ) :=
  log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)

variable {G ι A : Type} [Group G] [Finite G]

lemma rel_ne {D H : Subgroup G} : D.relIndex H ≠ 0 :=
  (show 0 < (D.subgroupOf H).index from Subgroup.index_pos).ne'

lemma log_inf (D H : Subgroup G) :
    log (Nat.card H : ℝ) = log (D.relIndex H : ℝ) + log (Nat.card ↥(D ⊓ H) : ℝ) := by
  have hp : D.relIndex H ≠ 0 := rel_ne
  rw [← D.relIndex_mul_card H, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hp)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma log_inf_le (D H : Subgroup G) :
    log (Nat.card H : ℝ) ≤ log (D.index : ℝ) + log (Nat.card ↥(D ⊓ H) : ℝ) := by
  rw [log_inf D H]
  refine add_le_add (log_mono_nat (Nat.pos_of_ne_zero rel_ne) ?_) le_rfl
  rw [← relIndex_top_right]
  exact relIndex_le_of_le_right le_top rel_ne

lemma log_inf_drop {D K : Subgroup G} (h : ¬ K ≤ D) :
    (1:ℝ)/2 + log (Nat.card ↥(D ⊓ K) : ℝ) ≤ log (Nat.card K : ℝ) := by
  have hn : D.relIndex K ≠ 1 := mt relIndex_eq_one.mp h
  have hp : D.relIndex K ≠ 0 := rel_ne
  have hi := log_mono_nat (by decide : 0 < 2) (by omega : 2 ≤ D.relIndex K)
  rw [Nat.cast_two] at hi
  rw [log_inf D K]
  exact add_le_add (half_le_log_two.trans hi) le_rfl

section
variable [Fintype ι] [DecidableEq ι]

omit [Finite G] in
private theorem shrink [Fintype G] [Fintype A] (P : Table G A) (U : URep G ι)
    (hu : Function.Injective U.mat) (hc : ClassTwo G) (K H : Subgroup G)
    (hk : ∀ x : G, ∀ y ∈ H, ⁅x,y⁆ ∈ K) :
    log (Nat.card H : ℝ) ≤ log (Nat.card (center G) : ℝ) +
      log (Nat.card K : ℝ) * (4 * log (Fintype.card ι : ℝ)) := by
  by_cases hK : K = ⊥
  · subst K
    have hh : H ≤ center G := by
      intro y hy
      exact mem_center_iff.mpr fun x => commutatorElement_eq_one_iff_mul_comm.mp
        (mem_bot.mp (hk x y hy))
    rw [card_bot, Nat.cast_one, log_one, zero_mul, add_zero]
    exact log_mono_nat Nat.card_pos (card_le_of_le hh)
  obtain ⟨z, hz, hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK)
  obtain ⟨a, ha, hd⟩ := separating P U hu (mt mem_bot.mpr hn)
  let D := radical (P.rep a)
  let E := (P.rep a).ker
  have he : ¬ K ≤ E := fun h => hd (h hz)
  have hlt : E ⊓ K < K := lt_of_le_not_ge inf_le_right (fun h => he (h.trans inf_le_left))
  have hi : ∀ x : G, ∀ y ∈ D ⊓ H, ⁅x,y⁆ ∈ E ⊓ K := by
    intro x y hy
    exact ⟨(mem_radical _ y).mp hy.1 x, hk x y hy.2⟩
  have ih := shrink P U hu hc (E ⊓ K) (D ⊓ H) hi
  have h₁ := log_inf_le D H
  have hd' : D.index = (P.dim a)^2 := radical_index P a hc
  rw [hd', Nat.cast_pow, log_pow, Nat.cast_two] at h₁
  have h₂ := log_mono_nat (P.pos a) (Clifford.dim_le P U ha)
  have h₃ := mul_le_mul_of_nonneg_right (log_inf_drop he) (log_natCast_nonneg (Fintype.card ι))
  linarith only [ih, h₁, h₂, h₃]
termination_by Nat.card K
decreasing_by exact card_lt_of_lt hlt

theorem class_two_order (U : URep G ι) (hu : Function.Injective U.mat) (hc : ClassTwo G) :
    log (Nat.card G : ℝ) ≤ log (Nat.card (center G) : ℝ) *
      (1 + 4 * log (Fintype.card ι : ℝ)) := by
  let : Fintype G := Fintype.ofFinite G
  have h := shrink (unitaryTable G) U hu hc (center G) ⊤ (fun x y _ => hc x y)
  rw [card_top] at h
  exact h.trans_eq (by ring)

end
end LogRank.Interaction.Solvable
