module
public import LogRank.Park.Family

/-! One regularizing subgroup per component, chosen before the other component. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

omit [AddCommGroup G] in
lemma entropy_const {c : ℝ} (hc : ∀ i, (F.P i).H = c) : F.h = c := by
  rw [h,show (fun i => (F.P i).H) = (fun _ => c) from funext hc,E_const]

/-- A minimum balances the size budget and the entropy retained in a quotient. -/
theorem minimize (c : ℝ) :
    ∃ U : AddSubgroup G, ∀ V : AddSubgroup G,
      (F.quotient U).h + c * size U ≤ (F.quotient V).h + c * size V := by
  let := Fintype.ofInjective (fun U : AddSubgroup G => (U : Set G)) SetLike.coe_injective
  let f (V : AddSubgroup G) := (F.quotient V).h + c * size V
  obtain ⟨V,_,hv⟩ := Finset.exists_min_image univ f univ_nonempty
  exact ⟨V,fun W => hv _ (mem_univ W)⟩

theorem sparse_quotient (c : ℝ) :
    ∃ U : AddSubgroup G, c * size U ≤ F.h ∧ (F.quotient U).Sparse c := by
  obtain ⟨U,hU⟩ := F.minimize c
  refine ⟨U,?_,((F.quotient U).sparse_iff c).mpr (fun W => ?_)⟩
  · have h := hU ⊥
    rw [h_bot,size_bot,mul_zero,add_zero] at h
    exact (le_add_of_nonneg_left (F.quotient U).h_nn).trans h
  · have h := hU (pre U W)
    rw [size_pre] at h
    rw [h_nested]
    linarith

def point (p : Law G) : Family G where
  I := Unit
  μ := atom ()
  P _ := p

omit [AddCommGroup G] in
@[simp] lemma h_point (p : Law G) : (point p).h = p.H :=
  (point p).entropy_const fun _ => rfl

@[simp] lemma h_point_proj (p : Law G) (V : AddSubgroup G) :
    ((point p).quotient V).h = (proj V p).H :=
  ((point p).quotient V).entropy_const fun _ => rfl

/-- One U works for every partner q and every comparison subgroup V. -/
theorem fixed_charge (p : Law G) (c : ℝ) (hc : 0 ≤ c) :
    ∃ U : AddSubgroup G, c * size U ≤ p.H ∧
      ∀ (q : Law G) (V : AddSubgroup G),
        inter p q ≤ hidden q U + (proj V (p ⊛ q)).H + c * size V := by
  obtain ⟨U,hU⟩ := (point p).minimize c
  simp only [h_point_proj] at hU
  refine ⟨U,?_,fun q V => ?_⟩
  · have h := hU ⊥
    rw [proj_bot,size_bot,mul_zero,add_zero] at h
    exact (le_add_of_nonneg_left (H_nonneg _)).trans h
  · have hv : (proj V p).H ≤ (proj V (p ⊛ q)).H := by
      rw [proj_conv,conv_comm]
      exact H_conv_ge _ _
    linarith only [inter_cost U p q,hU V,hv,mul_nonneg hc (size_nn U)]

end Family

end LogRank.Park
