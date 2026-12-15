module
public import LogRank.LinearNormalizer.Determinant

/-! Counting conjugation on a subgroup with an arbitrary cyclic determinant image. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections
open Interaction.Refine

variable {C : Subgroup D}

omit [Nonempty δ] in
theorem determinant_generators (d : D →* ℂˣ) (C : Subgroup D) :
    ∃ S : Finset D, (S : Set D) ⊆ C ∧ C ≤ closure (S : Set D) ∧
      (S.card:ℝ) ≤ 2 * log (Nat.card (C ⊓ d.ker : Subgroup D):ℝ) + 1 := by
  let K := C ⊓ d.ker
  obtain ⟨W,hw,hgen,hcard⟩ := relative_generators (bot_le : (⊥ : Subgroup D) ≤ K)
  rw [sup_bot_eq] at hgen
  rw [relIndex_bot_left] at hcard
  let M := C.map d
  let _ : Finite M := Finite.of_surjective _ (d.subgroupMap_surjective C)
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := M)
  obtain ⟨x,hx,hxa⟩ := mem_map.mp a.property
  refine ⟨insert x W,?_,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with h|h
    · exact h.symm ▸ hx
    exact (hw h).1
  · intro y hy
    let S := Subgroup.closure (↑(insert x W : Finset D) : Set D)
    have hx' : x ∈ S := subset_closure (mem_insert_self _ _)
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp (ha ⟨d y,⟨y,hy,rfl⟩⟩)
    have he : d (x^n) = d y := by
      rw [map_zpow,hxa]
      exact congrArg Subtype.val hn
    have hm : y * (x^n)⁻¹ ∈ K := by
      refine ⟨C.mul_mem hy (C.inv_mem (C.zpow_mem hx _)),?_⟩
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,he,mul_inv_cancel]
    have hs : K ≤ S := hgen.trans
      (closure_mono (show (W : Set D) ⊆ (insert x W : Finset D) from subset_insert _ _))
    have hy' := S.mul_mem (hs hm) (S.zpow_mem hx' n)
    rwa [inv_mul_cancel_right] at hy'
  exact (Nat.cast_le.mpr (card_insert_le x W)).trans
    (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add (log_generator_count hcard) le_rfl)

lemma centralizer_encoding [C.Normal] (d : D →* ℂˣ)
    (S : Finset D) (hs : (S : Set D) ⊆ C) (hg : C ≤ closure (S : Set D)) :
    (centralizer (C : Set D)).index ≤ Nat.card (C ⊓ d.ker : Subgroup D) ^ S.card := by
  let K := C ⊓ d.ker
  let R (g : D) (x : S) : K :=
    ⟨MulAut.conj g x * x.val⁻¹,C.mul_mem (Subgroup.Normal.conj_mem _ (hs x.property) g)
      (C.inv_mem (hs x.property)),by
        apply MonoidHom.mem_ker.mpr
        rw [MulAut.conj_apply,map_mul,map_mul,map_mul,map_inv,map_inv]
        exact mul_inv_eq_one.mpr (by rw [mul_comm (d g),mul_inv_cancel_right])⟩
  let F (a : D ⧸ centralizer (C : Set D)) := R a.out
  have hi : Function.Injective F := by
    intro a b h
    have hh : a.out⁻¹ * b.out ∈ centralizer C := by
      refine agree hg fun x hx => ?_
      exact mul_right_cancel (congrArg Subtype.val (congrFun h ⟨x,hx⟩))
    exact (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.mpr hh).trans
      (QuotientGroup.out_eq' b))
  rw [index_eq_card]
  have hh := Nat.card_le_card_of_injective F hi
  rwa [Nat.card_fun,show Nat.card S = S.card by rw [Nat.card_eq_fintype_card,
    Fintype.card_coe]] at hh

theorem centralizer_bound (hu : Function.Injective U.mat) (hp : Primitive U) [C.Normal]
    (hc : ⁅C,C⁆ ≤ centralizer C) :
    let T := log (Fintype.card δ:ℝ) * (1 + 4 * log (Fintype.card δ:ℝ))
    log ((centralizer (C : Set D)).index:ℝ) ≤ (2*T+1)*T := by
  intro T
  let K := C ⊓ (det U).ker
  have hk : ⁅K,K⁆ ≤ centralizer K :=
    (commutator_mono (show K ≤ C from inf_le_left) inf_le_left).trans
      (hc.trans (centralizer_le (show K ≤ C from inf_le_left)))
  have hb : log (Nat.card K:ℝ) ≤ T := classTwo_log hp hu hk inf_le_right
  obtain ⟨S,hs,hg,hh⟩ := determinant_generators (det U) C
  refine (log_nat_mono index_pos (centralizer_encoding (det U) S hs hg)).trans ?_
  rw [Nat.cast_pow,log_pow]
  have ht : (S.card:ℝ) ≤ 2*T+1 := hh.trans (by gcongr)
  exact mul_le_mul ht hb (log_natCast_nonneg _) ((Nat.cast_nonneg _).trans ht)

end LogRank.LinearNormalizer
