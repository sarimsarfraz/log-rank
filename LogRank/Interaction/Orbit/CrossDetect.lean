module
public import LogRank.Interaction.Orbit.Detect
public import LogRank.Interaction.Orbit.CrossCost

/-!
# Simultaneous detection between two orbits

The detecting subgroup is chosen before the transport witnesses or
their marginal laws. Translating one reference difference to align
its first endpoint leaves a difference internal to the second orbit.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Orbit Finset Real
open scoped Classical

variable {Q V : Type} [Group Q] [AddCommGroup V] [Fintype V]
    (ρ : Q →* AddMonoid.End V) {m d R q : ℝ} {X Z : Finset V}

theorem orbitCost_sub (y z : V) :
    orbitCost ρ (y-z) ≤ orbitCost ρ y + orbitCost ρ z := by
  have h : orbitSpan ρ (y-z) ≤ orbitSpan ρ y ⊔ orbitSpan ρ z := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    change ρ k (y-z) ∈ orbitSpan ρ y ⊔ orbitSpan ρ z
    rw [map_sub,sub_eq_add_neg]
    exact AddSubgroup.add_mem_sup (mem_orbitSpan ρ k y)
      ((orbitSpan ρ z).neg_mem (mem_orbitSpan ρ k z))
  exact (volume_mono h).trans (volume_subadd _ _)

theorem detect_cross (hd : 1 ≤ d) (hq : 0 ≤ q)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∃ g, ρ g x = y)
    (hZ : ∀ z ∈ Z, ∀ y ∈ Z, ∃ g, ρ g z = y)
    (hz : ∀ g z, z ∈ Z → ρ g z ∈ Z) (hcard : (Z.card:ℝ) ≤ d) :
    ∃ H : AddSubgroup V, Stable ρ H ∧ log (Nat.card H:ℝ) ≤ q * (1 + 4*log d) ∧
      ∀ x ∈ X, ∀ z ∈ Z, orbitCost ρ (z-x) ≤ q → z-x ∈ H := by
  by_cases h : ∃ x ∈ X, ∃ z ∈ Z, orbitCost ρ (z-x) ≤ q
  · obtain ⟨a,ha,b,hb,hcost⟩ := h
    have hB (y) : y ∈ Z ↔ ∃ g, ρ g b = y := by
      refine ⟨hZ b hb y,?_⟩
      rintro ⟨g,rfl⟩
      exact hz g b hb
    obtain ⟨J,hs,hv,hu⟩ := detect ρ b (mul_nonneg zero_le_two hq) hB hcard
    let I := orbitSpan ρ (b-a)
    refine ⟨I ⊔ J,(stable_orbitSpan ρ _).sup hs,?_,?_⟩
    · exact (volume_subadd I J).trans ((add_le_add hcost hv).trans_eq (by ring))
    intro x hx z hz' hc
    obtain ⟨g,rfl⟩ := hX a ha x hx
    have he : z - ρ g b = (z - ρ g a) - ρ g (b-a) := by rw [map_sub]; abel
    have hle : orbitCost ρ (z - ρ g b) ≤ 2*q := by
      rw [he]
      have h' := orbitCost_sub ρ (z-ρ g a) (ρ g (b-a))
      rw [orbitCost_eq] at h'
      linarith only [h',hc,hcost]
    exact AddSubgroup.mem_sup.mpr
      ⟨_,mem_orbitSpan ρ g (b-a),_,hu _ (hz g b hb) _ hz' hle,by rw [map_sub]; abel⟩
  refine ⟨⊥,stable_bot ρ,?_,fun x hx z hz hc => False.elim (h ⟨x,hx,z,hz,hc⟩)⟩
  rw [AddSubgroup.card_bot,Nat.cast_one,log_one]
  have := log_nonneg hd
  positivity

def detectorBudget (m d R : ℝ) := crossBudget m d R * (1 + 4 * log d)

/-- The observing subgroup is uniform over all pairs of label laws
and all possible witnesses obeying the single surprise bound m. -/
theorem transport_detector [Fintype Q] (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∃ g, ρ g x = y)
    (hZ : ∀ z ∈ Z, ∀ y ∈ Z, ∃ g, ρ g z = y)
    (hz : ∀ g z, z ∈ Z → ρ g z ∈ Z) (hcard : (Z.card:ℝ) ≤ d)
    (hxord : ∀ x ∈ X, (addOrderOf x:ℝ) ≤ R)
    (hzord : ∀ z ∈ Z, (addOrderOf z:ℝ) ≤ R) :
    ∃ H : AddSubgroup V, Stable ρ H ∧ log (Nat.card H:ℝ) ≤ detectorBudget m d R ∧
      ∀ x ∈ X, ∀ z ∈ Z, ∀ P T : Law V,
        (∀ v, 0 < P v → -log (P v) ≤ m) →
        (∀ v, 0 < T v → -log (T v) ≤ m) → Transport ρ P T x z → z-x ∈ H := by
  obtain ⟨H,hs,hv,hu⟩ := detect_cross ρ hd (crossBudget_nn hm hd hr) hX hZ hz hcard
  refine ⟨H,hs,hv,?_⟩
  intro x hx z hZ P T hP hT ht
  exact hu _ hx _ hZ (ht.cross_cost hm hP hT (fun g => hz g z hZ) hcard hzord (hxord x hx))

end LogRank.Interaction
