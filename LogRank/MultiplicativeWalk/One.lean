module

public import LogRank.MultiplicativeWalk.ApplicationsSpec
public import LogRank.MultiplicativeWalk.Main

/-!
# One-step adaptive criterion and fourth-root protocol
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real
variable {χ : I → X → Bool} {W : Submodule ℝ (X → ℝ)}
  {f : X → Y → Bool} {g : X → Bool} {A : Finset X}

lemma exists_generator (hg : ¬ Flat A g) {Q : I → Prop}
    (h : ∀ x x' : X, (∀ i, Q i → χ i x = χ i x') → g x = g x') :
    ∃ i, ¬ Flat A (χ i) ∧ Q i := by
  by_contra hn
  apply hg
  by_cases ha : A.Nonempty
  swap
  · exact ⟨false,fun x hx => (ha ⟨x,hx⟩).elim⟩
  obtain ⟨a,ha⟩ := ha
  refine ⟨g a,fun x hx => h x a ?_⟩
  intro i hi
  have hc : Flat A (χ i) := by_contra fun hp => hn ⟨i,hp,hi⟩
  obtain ⟨b,hb⟩ := hc
  exact (hb x hx).trans (hb a ha).symm

lemma defend_one {S : Finset X} (hf : Fits S W (fun x => sign (g x)))
    (hp : ∀ A ⊆ S, ¬ Flat A g →
      ∃ i, ¬ Flat A (χ i) ∧ Fits A W (fun x => sign (g x) * sign (χ i x))) :
    Defend χ g 1 S W := by
  refine ⟨hf,fun A ha => ?_⟩
  by_cases hg : Flat A g
  · exact Or.inl hg
  obtain ⟨i,hi,hv⟩ := hp A ha hg
  exact Or.inr ⟨i,hi,splitSpace W A (χ i),fun _ h => split_transfer h,
    (hf.restrict ha).split hv⟩

theorem Separates.adaptive [Fintype X] (hp : Separates χ f W) : Adaptive χ f W 1 := by
  intro y
  obtain ⟨hf,he⟩ := hp y
  refine defend_one ⟨_,hf,fun _ _ => rfl⟩ ?_
  intro A _ hg
  obtain ⟨i,hi,hv⟩ := exists_generator hg he
  exact ⟨i,hi,_,hv,fun _ _ => rfl⟩

theorem adaptive_one : ∃ C : ℝ, 1 ≤ C ∧ ∀ {I X Y : Type}
    [Fintype I] [Fintype X] [Fintype Y]
    (χ : I → X → Bool) (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (d : ℕ),
    1 ≤ d → finrank ℝ W ≤ d → Adaptive χ f W 1 →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (d:ℝ)^(1/4:ℝ) * log (2*(d:ℝ))^7 *
      log (2+(Fintype.card I:ℝ)) := by
  obtain ⟨C,hC,h⟩ := adaptive_root_bound
  refine ⟨C*2,by linarith,?_⟩
  intro I X Y _ _ _ χ f W d hd hv hp
  simpa only [Nat.cast_one,show (1:ℝ) + 1 = 2 by norm_num,show (3:ℝ) + 1 = 4 by norm_num]
    using h χ f W d 1 hd le_rfl hv hp

theorem one_step_bound : OneStepBound := by
  obtain ⟨C,hC,h⟩ := adaptive_one
  exact ⟨C,hC,fun χ f W d hd hv hp => h χ f W d hd hv hp.adaptive⟩

#print axioms one_step_bound

end LogRank.MultiplicativeWalk
