module
public import LogRank.Fractional.Sparse.Recursion

/-!
# Sparse profiles and the size of the difference set

Choose the stable set inside B. Its majority profile D contains A,
has size at most 2N/δ, and is right invariant under its period
subgroup. Left translates by elements of B⁻¹ all lie in B⁻¹B.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin
open scoped Classical

variable {G : Type} [Group G] {A B : Finset G} {N δ : ℝ}

def differences (B : Finset G) := (B ×ˢ B).image (fun p => p.1⁻¹*p.2)

lemma mem_differences {x y : G} (hx : x ∈ B) (hy : y ∈ B) : x⁻¹*y ∈ differences B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma triangle (A B : Finset G) :
    A.card * (differences B).card ≤ (productSet A B).card^2 := by
  let D := differences B
  let P := productSet A B
  have he (x : D) : ∃ p : G × G, (p.1 ∈ B ∧ p.2 ∈ B) ∧ p.1⁻¹*p.2 = x.val := by
    obtain ⟨p,hp,he⟩ := mem_image.mp x.property
    exact ⟨p,mem_product.mp hp,he⟩
  choose p hp hq using he
  let u (t : A × D) : P × P :=
    (⟨t.1.val*(p t.2).1,mul_mem_productSet t.1.property (hp t.2).1⟩,
     ⟨t.1.val*(p t.2).2,mul_mem_productSet t.1.property (hp t.2).2⟩)
  have hd (t : A × D) : (u t).1.val⁻¹ * (u t).2.val = t.2.val := by
    simp [u,mul_assoc,hq]
  have hu : Function.Injective u := by
    rintro ⟨a,x⟩ ⟨b,y⟩ hxy
    have hx : x = y := Subtype.ext ((hd (a,x)).symm.trans (by rw [hxy]; exact hd (b,y)))
    subst y
    have h : a.val * (p x).1 = b.val * (p x).1 := congrArg (fun z => z.1.val) hxy
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  have h := Fintype.card_le_of_injective u hu
  simpa only [P,D,Fintype.card_prod,Fintype.card_coe,pow_two] using h

lemma few_differences (h : Popular A B N δ) : δ^3 * (differences B).card ≤ N := by
  have ht : (A.card:ℝ) * (differences B).card ≤ (productSet A B).card^2 :=
    by exact_mod_cast triangle A B
  have hd := h.pos
  refine le_of_mul_le_mul_right ?_ h.scale
  calc
    _ = δ^2 * (δ*N * (differences B).card) := by ring
    _ ≤ δ^2 * ((A.card:ℝ) * (differences B).card) := by gcongr; exact h.both.1
    _ ≤ δ^2 * (productSet A B).card^2 := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = (δ*(productSet A B).card)^2 := (mul_pow _ _ _).symm
    _ ≤ N^2 := pow_le_pow_left₀ (by positivity) h.few _
    _ = N*N := pow_two _

structure ProfileData (A B X D : Finset G) (N δ : ℝ) : Prop where
  subset : X ⊆ B
  contains : A ⊆ D
  small : δ * D.card ≤ 2*N
  large : (δ/4)^rounds δ * (δ*N) ≤ X.card
  profile : Profile (fun x y => x*y ∈ productSet A B) X (δ/4) D

lemma profile_exists [Fintype G] (h : Popular A B N δ) :
    ∃ X D, ProfileData A B X D N δ := by
  have hd := h.pos
  have ht : 0 < δ/4 := by positivity
  have ht' : δ/4 < 1 := by linarith only [h.one]
  obtain ⟨X,hx,hn,hc,hs⟩ := h.gap.terminal ht ht'.le B h.right
  obtain ⟨D,hp⟩ := hs.profile hn
  refine ⟨X,D,hx,?_,?_,?_,hp⟩
  · intro a ha
    by_contra hh
    have hi : ((X.filter fun y => a*y ∈ productSet A B).card:ℝ) ≤ δ/4 * X.card := by
      convert hp.no a hh using 1
      congr 2
      ext; simp
    rw [filter_true_of_mem (fun y hy => mul_mem_productSet ha (hx hy))] at hi
    have hh' := mul_lt_of_lt_one_left (Nat.cast_pos.mpr (card_pos.mpr hn) : 0 < (X.card:ℝ)) ht'
    exact hh'.not_ge hi
  · have hi : 1/2 ≤ 1-δ/4 := by linarith only [h.one]
    have hm := (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg D.card)).trans hp.density
    linarith only [mul_le_mul_of_nonneg_left hm hd.le,h.few]
  exact (mul_le_mul_of_nonneg_left h.both.2 (by positivity)).trans hc

end LogRank.Fractional.Sparse
