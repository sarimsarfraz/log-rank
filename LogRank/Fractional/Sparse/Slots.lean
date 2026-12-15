module
public import LogRank.Fractional.Sparse.Profile

/-!
# Cosets of the two input domains

The left cosets meeting A are contained in D. Bound the right cosets
meeting B by applying the packing theorem only to translates inside
the difference set, using representatives from B⁻¹.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin Cosets
open scoped Classical

variable {G : Type} [Group G] {A B X D : Finset G} {N δ : ℝ}

def rows (K : Subgroup G) (A : Finset G) := A.image (key K)
def cols (K : Subgroup G) (B : Finset G) := B.image (fun b => key K b⁻¹)
def slots (K : Subgroup G) (A B : Finset G) := rows K A ×ˢ cols K B

lemma full_row {a : G} (ha : a ∈ D) (k : period D) :
    (key (period D) a).out * k.val ∈ D := by
  have hv := (coord (period D) a).property (key (period D) a).out
  rw [reconstruct] at hv
  exact (k.property _).mpr (hv.mp ha)

variable [Fintype G]

lemma rows_card (ha : A ⊆ D) :
    (rows (period D) A).card * Fintype.card (period D) ≤ D.card := by
  let K := period D
  let R := rows K A
  have he (q : R) (k : K) : q.val.out * k.val ∈ D := by
    obtain ⟨a,hx,hq⟩ := mem_image.mp q.property
    rw [← hq]
    exact full_row (ha hx) k
  let u (t : R × K) : D := ⟨t.1.val.out*t.2.val,he _ _⟩
  have hu : Function.Injective u := by
    rintro ⟨a,x⟩ ⟨b,y⟩ hxy
    have hh : a.val.out*x.val = b.val.out*y.val := congrArg Subtype.val hxy
    have hab : a = b := Subtype.ext ((key_mul K a.val x).symm.trans
      ((congrArg (key K) hh).trans (key_mul K b.val y)))
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  simpa only [R,K,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective u hu

lemma cols_card (K : Subgroup G) (B : Finset G) :
    B.card ≤ (cols K B).card * Fintype.card K := by
  let u (b : B) : cols K B × K :=
    (⟨key K b.val⁻¹,mem_image.mpr ⟨b.val,b.property,rfl⟩⟩,coord K b.val⁻¹)
  have hu : Function.Injective u := by
    intro b c h
    have he := congrArg (fun q : cols K B × K => q.1.val.out * q.2.val) h
    simp only [u,reconstruct] at he
    exact Subtype.ext (inv_injective he)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective u hu

lemma cols_pack (h : Popular A B N δ) (hp : ProfileData A B X D N δ) :
    (cols (period D) B).card * X.card^rounds δ ≤ 2 * (differences B).card^rounds δ := by
  let K := period D
  let J := cols K B
  have hv (j : J) : ∃ b ∈ B, key K b⁻¹ = j.val := mem_image.mp j.property
  choose b hb he using hv
  have hg (i j : J) (hij : (b i)⁻¹⁻¹ * (b j)⁻¹ ∈ K) : i = j :=
    Subtype.ext ((he i).symm.trans ((QuotientGroup.eq.mpr hij).trans (he j)))
  have hf := hp.profile.pack h.gap le_rfl (fun i => (b i)⁻¹) hg (differences B)
    (fun i _ hx => mem_differences (hb i) (hp.subset hx))
  rwa [Fintype.card_coe] at hf

end LogRank.Fractional.Sparse
