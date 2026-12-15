module

public import LogRank.Interaction.Clifford.Matched
public import LogRank.Interaction.Clifford.Pairing

/-!
# Exact descent through an abelian normal section

Let π map a normal subgroup H onto an abelian quotient N. The restrictions
of W and Y factor through π. Compare U ⊗ W with V ⊗ Y. A spectral pair
x,z can contribute only if the x-twist of U and z-twist of V have a common
H-constituent. If these pairs agree in an equivariant quotient of the
dual, the pairing descends exactly to the inertia subgroup of any common
label. No choice of an intertwiner is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G Q A N ι κ μ ν B : Type} [Group G] [Fintype G] [Group Q]
  {H : Subgroup G} [H.Normal] [AddCommGroup N] [Fintype N] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  (P : Table H A) (π : H →* Multiplicative N)
  (U : URep G ι) (V : URep G κ) (W : URep G μ) (Y : URep G ν)
  (ρ : Q →* AddMonoid.End N) (q : G →* Q)
  (he : ∀ g h, (π (conjH H g h)).toAdd = ρ (q g) (π h).toAdd)
  (hπ : Function.Surjective π) (hW : Factors π W) (hY : Factors π Y)

omit [H.Normal] in
theorem sum_zero_of_translates (H : Subgroup G) (f : G → ℂ)
    (h : ∀ g, ∑ k : H, f (g*(k:G)) = 0) : ∑ g, f g = 0 := by
  have he : (Fintype.card H:ℂ) * ∑ g, f g = ∑ g, ∑ k : H, f (g*(k:G)) := by
    rw [sum_comm]
    have hh (k : H) : ∑ g, f (g*(k:G)) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight (k:G)) f
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_eq_zero (fun g _ => h g)] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

local notation "𝒮" => spectralSystem P π W ρ q he hπ hW
local notation "𝒯" => spectralSystem P π Y ρ q he hπ hY

theorem partialChar_translate (x : AddChar N ℂ) (g : G) (k : H) :
    (𝒮).partialChar x (g*(k:G)) = x (π k).toAdd * (𝒮).partialChar x g := by
  change (W.mat (g*(k:G)) * spectral P π W x).trace =
    x (π k).toAdd * (W.mat g * spectral P π W x).trace
  rw [map_mul,Matrix.mul_assoc,spectral_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem unmatched_sectionPair {x z : AddChar N ℂ} (hne : ¬ Matched P π U V x z) :
    sectionPair U V 𝒮 𝒯 x z = 0 := by
  rw [sectionPair,pairing]
  apply sum_zero_of_translates H
  intro g
  have heq := congrArg (fun c => c * ((𝒮).partialChar x g * conj ((𝒯).partialChar z g)))
    (unmatched_translate P π U V hne g)
  rw [sum_mul,zero_mul] at heq
  refine Eq.trans (sum_congr rfl fun k _ => ?_) heq
  rw [partialChar_translate,partialChar_translate]
  simp only [map_mul]
  ring

theorem matched_of_sectionPair {x z : AddChar N ℂ}
    (hp : sectionPair U V 𝒮 𝒯 x z ≠ 0) : Matched P π U V x z :=
  by_contra fun hn => hp (unmatched_sectionPair P π U V W Y ρ q he hπ hW hY hn)

include he hπ hW hY in
theorem exists_matched (hp : 0 < overlap (U.tensor W) (V.tensor Y)) :
    ∃ x ∈ spectrum P π W, ∃ z ∈ spectrum P π Y, Matched P π U V x z := by
  have hn : ∃ x z, sectionPair U V 𝒮 𝒯 x z ≠ 0 := by
    by_contra! h
    have heq := sectionPair_sum U V 𝒮 𝒯
    rw [pairing_char,sum_eq_zero (fun x _ => sum_eq_zero fun z _ => h x z)] at heq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr hp.ne')) heq.symm
  obtain ⟨x,z,hxz⟩ := hn
  obtain ⟨hx,hz⟩ := sectionPair_active U V 𝒮 𝒯 hxz
  rw [spectralSystem_labels] at hx hz
  exact ⟨x,hx,z,hz,matched_of_sectionPair P π U V W Y ρ q he hπ hW hY hxz⟩

variable (r : AddChar N ℂ → B) (β : G →* Equiv.Perm B)
  (hr : ∀ g x, r (dualAction ρ (q g) x) = β g (r x))

def grouped : System W β := (𝒮).coarse r β hr

local notation "𝒜" => grouped P π W ρ q he hπ hW r β hr
local notation "ℬ" => grouped P π Y ρ q he hπ hY r β hr

@[simp] theorem grouped_labels : (𝒜).labels = (spectrum P π W).image r := by
  exact ((𝒮).coarse_labels r β hr).trans (congrArg (image r)
    (spectralSystem_labels P π W ρ q he hπ hW))

theorem grouped_scalar {b : B} (h : H) (hh : (h:G) ∈ inertia β b) (z : ℂ)
    (hz : ∀ x ∈ spectrum P π W, r x = b → x (π h).toAdd = z) :
    ((𝒜).block b).mat ⟨h,hh⟩ = z • (1 : Matrix _ _ ℂ) := by
  have hp : W.mat (h:G) * (𝒜).p b = z • (𝒜).p b := by
    change W.mat (h:G) * (𝒮).piece r b = z • (𝒮).piece r b
    rw [System.piece,Matrix.mul_sum,Finset.smul_sum]
    refine sum_congr rfl fun x _ => ?_
    split
    · rename_i hrx
      change W.mat (h:G) * spectral P π W x = z • spectral P π W x
      by_cases hx : x ∈ spectrum P π W
      · rw [spectral_mul,hz x hx hrx]
      have heq : spectral P π W x = 0 := by_contra fun hn => hx ((spectral_ne P π W x).mp hn)
      rw [heq,Matrix.mul_zero,smul_zero]
    rw [Matrix.mul_zero,smul_zero]
  let F := (𝒜).basis b
  have heq : W.mat (h:G) * F.J = z • F.J := by
    have ht := congrArg (· * F.J) hp
    rw [Matrix.mul_assoc,Matrix.smul_mul,F.mul_embedding] at ht
    exact ht
  change F.Jᴴ * W.mat (h:G) * F.J = z • (1 : Matrix _ _ ℂ)
  rw [Matrix.mul_assoc,heq,Matrix.mul_smul,F.orth]

variable (hm : ∀ x ∈ spectrum P π W, ∀ z ∈ spectrum P π Y, Matched P π U V x z → r x = r z)

include hm in
theorem matched_diagonal (a b : B) (hne : a ≠ b) : sectionPair U V 𝒜 ℬ a b = 0 := by
  refine sectionPair_coarse_diagonal U V 𝒮 𝒯 r r β hr hr ?_ a b hne
  intro x hx z hz hp
  rw [spectralSystem_labels] at hx hz
  exact hm _ hx _ hz (matched_of_sectionPair P π U V W Y ρ q he hπ hW hY hp)

include hm

theorem character_descent (hWi : W.Scalar) {b : B} (hb : b ∈ (spectrum P π W).image r) :
    pairing U V W.chi Y.chi = ((inertia β b).index:ℂ) *
      pairing (U.restrict (inertia β b)) (V.restrict (inertia β b))
        ((𝒜).block b).chi ((ℬ).block b).chi :=
  pairing_descent U V 𝒜 ℬ hWi ((grouped_labels P π W ρ q he hπ hW r β hr).symm ▸ hb)
    (matched_diagonal P π U V W Y ρ q he hπ hW hY r β hr hm)

theorem descent (hWi : W.Scalar) {b : B} (hb : b ∈ (spectrum P π W).image r) :
    overlap (U.tensor W) (V.tensor Y) =
      overlap ((U.restrict (inertia β b)).tensor ((𝒜).block b))
        ((V.restrict (inertia β b)).tensor ((ℬ).block b)) :=
  overlap_descent U V 𝒜 ℬ hWi ((grouped_labels P π W ρ q he hπ hW r β hr).symm ▸ hb)
    (matched_diagonal P π U V W Y ρ q he hπ hW hY r β hr hm)

include he hπ hW hY hr

theorem vanishing (hd : Disjoint ((spectrum P π W).image r) ((spectrum P π Y).image r)) :
    overlap (U.tensor W) (V.tensor Y) = 0 := by
  refine overlap_disjoint U V 𝒜 ℬ ?_
    (matched_diagonal P π U V W Y ρ q he hπ hW hY r β hr hm)
  rwa [grouped_labels,grouped_labels]

theorem common_labels (hWi : W.Scalar) (hYi : Y.Scalar)
    (hp : 0 < overlap (U.tensor W) (V.tensor Y)) :
    (spectrum P π W).image r = (spectrum P π Y).image r := by
  have ht := overlap_positive_labels U V 𝒜 ℬ hWi hYi
    (matched_diagonal P π U V W Y ρ q he hπ hW hY r β hr hm) hp
  rwa [grouped_labels,grouped_labels] at ht

end LogRank.Interaction.Clifford
