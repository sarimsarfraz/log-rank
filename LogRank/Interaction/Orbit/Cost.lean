module
public import LogRank.Interaction.Orbit.Density
public import LogRank.Interaction.Hidden.Model
public import LogRank.Entropy.Separate

/-!
# Logarithmic cost from approximate translation invariance

A total variation bound gives a Hellinger affinity threshold. The
finite entropy covering lemma then supplies generators that are
differences of supported labels. Submodularity extends the bound
from a majority of shifts to the entire group orbit.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

namespace Orbit
variable {Q V Ω : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype Ω]

private theorem affin_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y - |x-y| ≤ 2 * (√x * √y) := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [sq_sqrt hx,mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [sq_sqrt hy,mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg y)]

theorem affinity_of_tv (ν : Law V) (z : V) :
    1 - tv ν (ν.shift z) ≤ ν.affinity z := by
  have h := sum_le_sum (s := univ) fun x _ => affin_point (ν.nn x) ((ν.shift z).nn x)
  rw [sum_sub_distrib,sum_add_distrib,ν.total,Law.total,← mul_sum] at h
  unfold tv affinity
  simp only [shift_apply] at h ⊢
  linarith

theorem covered_family (ρ : Q →* AddMonoid.End V) {S : Finset V}
    {R : ℝ} (hr : 1 ≤ R) (ho : ∀ x ∈ S, (addOrderOf x:ℝ) ≤ R) (s : Finset V)
    (hs : ∀ θ ∈ s, ∀ g, ∃ x ∈ S, ∃ y ∈ S, ρ g θ = x-y) (ν : Law V)
    (hv : ∀ θ ∈ s, (uniform Q).prob (fun g => 1/2 < tv ν (ν.shift (ρ g θ))) ≤ 1/2) :
    volume (AddSubgroup.closure (s : Set V)) ≤ 32 * ν.H * log R := by
  obtain ⟨B,hB,hb,hspan⟩ := ν.cover_affinity S (by norm_num : (0:ℝ) ≤ 1/2)
  let H := AddSubgroup.closure (B : Set V)
  have hm : ∀ θ ∈ s, (uniform Q).prob (fun g => ρ g θ ∉ H) ≤ 1/2 := by
    intro θ hθ
    refine le_trans ((uniform Q).prob_mono ?_) (hv θ hθ)
    intro g hg
    obtain ⟨a,ha,c,hc,he⟩ := hs θ hθ g
    apply lt_of_not_ge
    intro h
    apply hg
    rw [he] at h ⊢
    exact hspan a ha c hc (by linarith [affinity_of_tv ν (a-c)])
  have horder : ∀ b ∈ B, (addOrderOf b:ℝ) ≤ R^2 := by
    intro b hb
    obtain ⟨a,ha,c,hc,rfl⟩ := hB b hb
    rw [sq]
    have hf := Nat.cast_le (α := ℝ) |>.mpr (order_sub a c)
    rw [Nat.cast_mul] at hf
    exact hf.trans (mul_le_mul (ho a ha) (ho c hc) (Nat.cast_nonneg _) (zero_le_one.trans hr))
  have hlog := volume_generated B horder
  rw [log_pow] at hlog
  push_cast at hlog
  have hc : (B.card:ℝ) ≤ 8 * ν.H := by linarith
  refine (whole_family ρ H s hm).trans ?_
  unfold H
  linarith only [hlog,mul_le_mul_of_nonneg_right hc (log_nonneg hr)]

theorem covered_cost (ρ : Q →* AddMonoid.End V) {θ : V} {S : Finset V}
    {R : ℝ} (ho : ∀ x ∈ S, (addOrderOf x:ℝ) ≤ R)
    (hs : ∀ g, ∃ x ∈ S, ∃ y ∈ S, ρ g θ = x-y) (ν : Law V)
    (hv : (uniform Q).prob (fun g => 1/2 < tv ν (ν.shift (ρ g θ))) ≤ 1/2) :
    orbitCost ρ θ ≤ 32 * ν.H * log R := by
  obtain ⟨x,hx,_,_,_⟩ := hs 1
  have hr : 1 ≤ R := (Nat.one_le_cast.mpr (addOrderOf_pos x)).trans (ho x hx)
  let s := univ.image fun g => ρ g θ
  have he : (s : Set V) = Set.range fun g => ρ g θ := by simp [s]
  change volume (AddSubgroup.closure (Set.range fun g => ρ g θ)) ≤ _
  rw [← he]
  refine covered_family ρ hr ho s ?_ ν ?_
  · intro v hv g
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    rw [← act_mul]
    exact hs _
  intro v h
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  simp_rw [← act_mul]
  exact (uniform_right k (fun g => 1/2 < tv ν (ν.shift (ρ g θ)))).le.trans hv

variable (μ : Law Ω) (X Y : Ω → V) (ρ : Q →* AddMonoid.End V) {θ : V}

omit [AddCommGroup V] in
theorem event_push (P : V → Prop) :
    (μ.push X).prob P = μ.prob (fun w => P (X w)) := by rw [prob_E,prob_E,E_push]

theorem translates_realized (hspread : μ.push (fun w => Y w-X w) =
      (uniform Q).push (fun g => ρ g θ))
    (g : Q) : ∃ w, 0 < μ w ∧ Y w-X w = ρ g θ := by
  rw [← push_pos_iff μ (fun w => Y w-X w),hspread]
  exact (show 0 < uniform Q g by rw [uniform_apply]; positivity).trans_le
    ((uniform Q).le_push (fun g => ρ g θ) g)

omit [AddCommGroup V] in
theorem same_support {S : Finset V} (hstation : μ.push X = μ.push Y)
    (hs : ∀ w, 0 < μ w → X w ∈ S) (w : Ω) (hw : 0 < μ w) : Y w ∈ S := by
  have hp : 0 < μ.push X (Y w) := by rw [hstation]; exact hw.trans_le (μ.le_push Y _)
  obtain ⟨u,hu,he⟩ := (μ.push_pos_iff X _).mp hp
  rw [← he]
  exact hs u hu

theorem cost_of_tv {S : Finset V} {R : ℝ}
    (hstation : μ.push X = μ.push Y)
    (hspread : μ.push (fun w => Y w-X w) = (uniform Q).push (fun g => ρ g θ))
    (hs : ∀ w, 0 < μ w → X w ∈ S) (ho : ∀ x ∈ S, (addOrderOf x:ℝ) ≤ R)
    (ν : Law V) (hv : μ.prob (fun w => 1/2 < tv ν (ν.shift (Y w-X w))) ≤ 1/2) :
    orbitCost ρ θ ≤ 32 * ν.H * log R := by
  refine covered_cost ρ ho ?_ ν ?_
  · intro g
    obtain ⟨w,hw,hg⟩ := translates_realized μ X Y ρ hspread g
    exact ⟨Y w,same_support μ X Y hstation hs w hw,X w,hs w hw,hg.symm⟩
  let P (v : V) := 1/2 < tv ν (ν.shift v)
  rw [← event_push _ (fun g => ρ g θ) P,← hspread,event_push]
  exact hv

end Orbit
end LogRank.Interaction
