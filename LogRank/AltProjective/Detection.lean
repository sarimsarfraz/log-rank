module

public import LogRank.AltProjective.Central
public import LogRank.Sections.Types
public import LogRank.UnitaryBasis

/-!
# Counting independent obstructions to splitting
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy Interaction.Clifford Sections
open Real (log log_le_log)
open scoped Matrix

variable {E A ι : Type} [Group E] [Group A] [Fintype ι] [DecidableEq ι]
  {π : E →* A} {U : URep E ι}

/-- Every nonidentity element in the kernel is represented by a scalar other
than 1. Faithfulness away from the kernel is irrelevant. -/
def Detects (π : E →* A) (U : URep E ι) : Prop :=
  ∀ x, π x = 1 → x ≠ 1 → ∃ z : ℂ, z ≠ 1 ∧ U.mat x = z • 1

variable [Fintype E]

/-- An obstruction to splitting acts nontrivially on every constituent. -/
lemma Detects.visible (h : Detects π U) {L H : Subgroup E}
    (hl : L ≤ H) (ho : ∃ x ∈ L, π x = 1 ∧ x ≠ 1)
    {Y : Type} [Fintype Y] (P : Table H Y) {a : Y} (ha : a ∈ types P U) :
    Visible H.subtype (P.rep a) L := by
  obtain ⟨x,hx,he,hx'⟩ := ho
  obtain ⟨z,hz,hm⟩ := h x he hx'
  let y : H := ⟨x,hl hx⟩
  obtain ⟨M,hM,hn⟩ := inter_exists P (U.restrict H) ha
  have hh := (URep.mem_inter_iff _ _ _).mp hM y
  intro hker
  have hy := ((P.rep a).mem_ker y).mp (hker (show y ∈ L.comap H.subtype from hx))
  rw [hy, Matrix.mul_one, U.restrict_mat, show (y:E) = x from rfl, hm,
    Matrix.smul_mul, Matrix.one_mul] at hh
  exact hz (smul_left_injective ℂ hn (hh.trans (one_smul ℂ M).symm))

variable [Nonempty ι]

/-- A degree d action can carry a scalar obstruction on at most 4 log d
pairwise commuting perfect subgroups. -/
theorem Detects.obstruction_count (h : Detects π U) {s : Finset (Subgroup E)}
    (hc : Commutes s) (hp : ∀ L ∈ s, ⁅L,L⁆ = L)
    (ho : ∀ L ∈ s, ∃ x ∈ L, π x = 1 ∧ x ≠ 1) :
    (s.card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  let H := Joined s
  let P := unitaryTable H
  obtain ⟨a,ha⟩ := types_nonempty P U
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  have hker : H.subtype.ker ≤ (P.rep a).ker :=
    ((MonoidHom.ker_eq_bot_iff _).mpr H.subtype_injective).le.trans bot_le
  have hh := support_size (scalar P a) hker hc (range_subtype H) hp (Subset.refl s)
    (fun L hL => h.visible (le_joined hL) (ho _ hL) P ha)
  rw [Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr (P.pos _)) (Nat.cast_le.mpr (type_dim_le P U ha))) (by norm_num))

/-- At least one large enough family member must split. Each failure
would contribute a new visible perfect factor on the same constituent. -/
theorem Cover.some_clean (c : Cover π) (h : Detects π U)
    {I : Type} [Fintype I] (L : I → Subgroup A) (hp : ∀ i, ⁅L i,L i⁆ = L i)
    (hc : Pairwise fun i j => L i ≤ centralizer (L j : Set A))
    (hn : 4 * log (Fintype.card ι:ℝ) < Fintype.card I) :
    ∃ i, Clean π (L i) := by
  by_contra hfail
  unfold Clean at hfail
  push Not at hfail
  let F (i) := derived π (L i)
  let s := univ.image F
  have hi : Function.Injective F := by
    intro i j he
    by_contra hij
    have hcomm : F i ≤ centralizer (F i : Set E) := by
      rw [show (F i : Set E) = F j from congrArg SetLike.coe he]
      exact c.commute (hc hij)
    have hbot := commutator_eq_bot_iff_le_centralizer.mpr hcomm
    have heq : F i = ⊥ := (c.perfect (hp i)).symm.trans hbot
    obtain ⟨x,hx,_,hne⟩ := hfail i
    exact hne (Subgroup.mem_bot.mp (heq ▸ (show x ∈ F i from hx)))
  have hs : Commutes s := by
    intro K hK M hM hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hM
    exact c.commute (hc (fun he => hne (congrArg F he)))
  have ht : ∀ K ∈ s, ⁅K,K⁆ = K := by
    intro K hK
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
    exact c.perfect (hp i)
  have hm : ∀ K ∈ s, ∃ x ∈ K, π x = 1 ∧ x ≠ 1 := by
    intro K hK
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
    exact hfail i
  have hh := h.obstruction_count hs ht hm
  rw [show s.card = Fintype.card I by unfold s; rw [card_image_of_injective _ hi,card_univ]] at hh
  exact hn.not_ge hh

end LogRank.AltProjective
