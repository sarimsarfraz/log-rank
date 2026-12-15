module
public import LogRank.Interaction.Orbit.Alternatives
public import LogRank.Interaction.Orbit.Periods

/-!
# The cost of the cross displacement

Collapse alternatives using the common noise. Each translated
displacement now shifts the first coset-mass function to the second.
All translates therefore differ from the original displacement by
periods. The period group and one cyclic subgroup suffice.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Heat Orbit Finset Real
open scoped Classical

variable {Q V : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V]
    {ρ : Q →* AddMonoid.End V} {m d R : ℝ} {x z : V} {P T : Law V}

def crossBudget (m d R : ℝ) : ℝ := shiftBudget m d R + m + 2 * log R

theorem crossBudget_nn (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R) : 0 ≤ crossBudget m d R :=
  add_nonneg (add_nonneg (shiftBudget_nn hd hr m) (zero_le_one.trans hm))
    (mul_nonneg zero_le_two (log_nonneg hr))

theorem Transport.shift_cosets (h : Transport ρ P T x z) {H : AddSubgroup V}
    (hH : ∀ i j, ρ i x = ρ j x → ρ i z - ρ j z ∈ H) (k : Q) (v : V) :
    cosetMass T H (v + ρ k (z-x)) = cosetMass P H v := by
  obtain ⟨Ω,_,μ,g,a,b,hg,hstep,ha,hb,_,_⟩ := h
  have hk : 0 < μ.push g k := by rw [hg,uniform_apply]; positivity
  obtain ⟨w,hw,hk⟩ := (μ.push_pos_iff g k).mp hk
  let X (t : Ω) := ρ (g t) x
  rw [cosetMass,cosetMass,← ha w hw,← hb w hw,prob_E,prob_E,E_push,E_push]
  refine (posterior μ X w).E_congr fun t ht => ?_
  obtain ⟨ht,he⟩ := (posterior_pos_iff μ X hw t).mp ht
  unfold X at he
  rw [hk] at he
  have hc : v + ρ k (z-x) - b t = (v-a t) + (ρ k z - ρ (g t) z) := by
    have hb := hstep t ht
    rw [he] at hb
    rw [map_sub,← sub_add_cancel (b t) (a t),← hb]
    abel
  rw [hc,H.add_mem_cancel_right (hH _ _ he.symm)]

theorem Transport.span_le_periods (h : Transport ρ P T x z) {H : AddSubgroup V}
    (hH : ∀ i j, ρ i x = ρ j x → ρ i z - ρ j z ∈ H) :
    orbitSpan ρ (z-x) ≤ periods P H ⊔ AddSubgroup.zmultiples (z-x) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g,rfl⟩
  refine AddSubgroup.mem_sup.mpr ⟨ρ g (z-x) - (z-x),?_,z-x,AddSubgroup.mem_zmultiples _,
    sub_add_cancel _ _⟩
  intro v
  rw [← h.shift_cosets hH 1 (v + (ρ g (z-x) - (z-x))),act_one,
    add_assoc,sub_add_cancel,h.shift_cosets hH]

theorem Transport.cross_cost (h : Transport ρ P T x z)
    (hm : 1 ≤ m) (hP : ∀ v, 0 < P v → -log (P v) ≤ m)
    (hT : ∀ v, 0 < T v → -log (T v) ≤ m)
    {Z : Finset V} (hz : ∀ k, ρ k z ∈ Z) (hcard : (Z.card:ℝ) ≤ d)
    (ho : ∀ y ∈ Z, (addOrderOf y:ℝ) ≤ R) (hx : (addOrderOf x:ℝ) ≤ R) :
    orbitCost ρ (z-x) ≤ crossBudget m d R := by
  obtain ⟨H,hcost,hH⟩ := h.alternatives hm hP hT hz hcard ho
  have hz' : (addOrderOf z:ℝ) ≤ R := ho z (by simpa using hz 1)
  have hr : 1 ≤ R := (Nat.one_le_cast.mpr (addOrderOf_pos x)).trans hx
  have hu : volume (AddSubgroup.zmultiples (z-x)) ≤ 2 * log R := by
    have hd := Nat.cast_le (α := ℝ) |>.mpr (order_sub z x)
    rw [Nat.cast_mul] at hd
    have he := log_le_log (Nat.cast_pos.mpr (addOrderOf_pos (z-x))) (hd.trans
      (mul_le_mul hz' hx (Nat.cast_nonneg _) (zero_le_one.trans hr)))
    rw [log_mul (zero_lt_one.trans_le hr).ne' (zero_lt_one.trans_le hr).ne'] at he
    rw [volume,Nat.card_eq_fintype_card,Fintype.card_zmultiples,two_mul]
    exact he
  exact (volume_mono (h.span_le_periods hH)).trans ((volume_subadd _ _).trans
    (add_le_add ((periods_cost P H hP).trans (add_le_add_left hcost _)) hu))

end LogRank.Interaction
