module
public import LogRank.Sections.Single

/-! Each orbit of visible components meets any one occurring type. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Interaction.Clifford
open scoped Matrix ComplexOrder
variable {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : URep G ι} {V : URep G κ} [Fintype G] [Fintype A]
  {p : G →* Q} {s t : Finset (Subgroup Q)} {L : Subgroup Q}

lemma cover_bound {α β : Type} {r : Finset α} {t : Finset β} (f : α → Finset β)
    (h : ∀ b ∈ t, ∃ a ∈ r, b ∈ f a) {D : ℝ} (hf : ∀ a ∈ r, ((f a).card:ℝ) ≤ D) :
    (t.card:ℝ) ≤ r.card * D := by
  have ht : t ⊆ r.biUnion f := fun _ hb => mem_biUnion.mpr (h _ hb)
  refine (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul r (fun a => ((f a).card:ℝ)) D hf

variable (P : Table ((Joined s).comap p) A)
include P in
lemma visible_count (hp : Function.Surjective p) (hk : p.ker ≤ U.ker) (hc : Commutes s)
    (hper : ∀ L ∈ s, Component L) :
    ((s.filter (Visible p U)).card:ℝ) ≤ Fintype.card ι * (4 * log (Fintype.card ι:ℝ)) := by
  refine (cover_bound (t := s.filter (Visible p U)) (r := types P U) (active P) ?_
    (fun _ ha => active_bound P hp hk hc hper ha)).trans ?_
  · intro K hK
    obtain ⟨hl,hv⟩ := mem_filter.mp hK
    obtain ⟨a,ha,he⟩ := visible_type P hv hl
    exact ⟨a,ha,mem_filter.mpr ⟨hl,he⟩⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (types_card P U))
    (mul_nonneg (by norm_num) (log_natCast_nonneg _))

lemma Visible.back [((Joined s).comap p).Normal] {a : A} {g : G}
    (h : Visible (partMap p s) (P.rep (act P g a)) L) :
    Visible (partMap p s) (P.rep a) (turn (p g⁻¹) L) := by
  intro hn
  apply h
  intro x hx
  have he : conjH _ g⁻¹ x ∈ (turn (p g⁻¹) L).comap (partMap p s) := by
    refine ⟨_,hx,?_⟩
    change p g⁻¹ * p (x : G) * (p g⁻¹)⁻¹ = p (conjH _ g⁻¹ x : G)
    rw [conjH_apply,map_mul,map_mul,map_inv p (g⁻¹)]
  rw [URep.mem_ker,← URep.chi_id_iff]
  change P.chi (act P g a) x = P.chi (act P g a) 1
  rw [chi_act,chi_act,map_one]
  exact ((P.rep a).chi_id_iff _).mpr (((P.rep a).mem_ker _).mp (hn he))

variable [Finite Q]

lemma visible_cover (hs : Stable s) (hu : U.Scalar) {a : A} (ha : a ∈ types P U) :
    ∀ L ∈ s.filter (Visible p U), ∃ K ∈ active P a, L ∈ Sections.orbit K := by
  let _ := hs.normal
  intro L hL
  obtain ⟨hl,hv⟩ := mem_filter.mp hL
  obtain ⟨b,hb,hh⟩ := visible_type P hv hl
  obtain ⟨g,rfl⟩ := transitive_full P U hu ha hb
  exact ⟨_,mem_filter.mpr ⟨hs L hl (p g⁻¹),Visible.back P hh⟩,
    Sections.mem_orbit.mpr ⟨(p g⁻¹)⁻¹,by rw [← turn_mul,inv_mul_cancel,turn_one]⟩⟩

include P in
lemma few_visible [Nonempty ι] {m : ℝ} (hm : 0 ≤ m)
    (hp : Function.Surjective p) (hk : p.ker ≤ U.ker) (hc : Commutes s)
    (hper : ∀ L ∈ s, Component L) (hs : Stable s) (hu : U.Scalar)
    (ho : ∀ L ∈ s, ((Sections.orbit L).card:ℝ) ≤ m) :
    ((s.filter (Visible p U)).card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) * m := by
  obtain ⟨a,ha⟩ := types_nonempty P U
  exact (cover_bound Sections.orbit (visible_cover P hs hu ha)
    (fun K hk => ho K (mem_filter.mp hk).1)).trans
      (mul_le_mul_of_nonneg_right (active_bound P hp hk hc hper ha) hm)

end LogRank.Sections
