module
public import LogRank.Sections.Support

/-! A factor is visible precisely when it is visible on one constituent. -/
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

lemma sub_kernel (P : Table G A) {a : A} (ha : a ∈ occurs P U) :
    U.ker ≤ (P.rep a).ker := by
  obtain ⟨M,hM,hn⟩ := inter_exists P U ha
  obtain ⟨c,hc⟩ := P.schur a _ (URep.inter_mul_adjoint (URep.inter_adjoint hM))
  rw [Matrix.conjTranspose_conjTranspose] at hc
  have hc' : c ≠ 0 := by
    intro he
    apply hn
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hc,he,zero_smul,Matrix.trace_zero]
  intro g hg
  have he := (URep.mem_inter_iff _ _ _).mp hM g
  rw [(U.mem_ker _).mp hg,Matrix.one_mul] at he
  have hh := congrArg (fun T => Mᴴ * T) he
  rw [← Matrix.mul_assoc,hc,Matrix.smul_mul,Matrix.one_mul] at hh
  exact ((P.rep a).mem_ker _).mpr (smul_right_injective _ hc' hh.symm)

lemma some_visible (P : Table G A) (hv : Visible p U L) :
    ∃ a ∈ occurs P U, Visible p (P.rep a) L := by
  by_contra! hh
  apply hv
  intro x hx
  rw [U.mem_ker,← U.chi_id_iff,P.decompose U,Table.combine]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : 0 < P.multiplicity U a
  · have he : L.comap p ≤ (P.rep a).ker := not_not.mp (hh a ((mem_occurs _ _ _).mpr ha))
    rw [Table.chi,((P.rep a).chi_id_iff x).mpr (((P.rep a).mem_ker x).mp (he hx))]
  simp [Nat.eq_zero_of_not_pos ha]

abbrev partMap (p : G →* Q) (s : Finset (Subgroup Q)) :
    (Joined s).comap p →* Q := p.comp ((Joined s).comap p).subtype

omit [Fintype G] in
lemma part_range (hp : Function.Surjective p) (s : Finset (Subgroup Q)) :
    (partMap p s).range = Joined s := by
  rw [partMap,← MonoidHom.map_range,range_subtype,map_comap_eq_self_of_surjective hp]

omit [Fintype G] in
lemma part_kernel (hk : p.ker ≤ U.ker) (s : Finset (Subgroup Q)) :
    (partMap p s).ker ≤ (U.restrict ((Joined s).comap p)).ker :=
  fun _ h => hk h

omit [Fintype G] in
lemma Visible.part (hv : Visible p U L) (hl : L ∈ s) :
    Visible (partMap p s) (U.restrict ((Joined s).comap p)) L := by
  intro ht
  apply hv
  intro g hg
  exact ht (show (⟨g,le_joined hl hg⟩ : (Joined s).comap p) ∈ L.comap (partMap p s) from hg)

variable (P : Table ((Joined s).comap p) A)

lemma visible_type (hv : Visible p U L) (hl : L ∈ s) :
    ∃ a ∈ types P U, Visible (partMap p s) (P.rep a) L :=
  some_visible P (hv.part hl)

def active (a : A) := s.filter (Visible (partMap p s) (P.rep a))

lemma active_bound (hp : Function.Surjective p) (hk : p.ker ≤ U.ker) (hc : Commutes s)
    (hper : ∀ L ∈ s, Component L) {a : A} (ha : a ∈ types P U) :
    ((active P a).card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos _⟩⟩
  have hh := active_size (scalar P a) ((part_kernel hk s).trans (sub_kernel P ha)) hc
    (part_range hp s) (fun K hk => (hper K hk).perfect)
  rw [Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (log_nat_mono (P.pos _) (type_dim_le P U ha))
    (by norm_num))

end LogRank.Sections
