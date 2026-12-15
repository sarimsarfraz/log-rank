module
public import LogRank.Fractional.Domain.Shifts

/-!
# Coordinates for a left coset partition

All formulas use the order of factors displayed. No normality is
assumed. The shifted form g K z uses the same public right shift z on
each cell of the partition.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Cosets
open Finset
open scoped Classical Matrix

variable {G : Type} [Group G] (K : Subgroup G)

def key (x : G) : G ⧸ K := QuotientGroup.mk x

def coord (x : G) : K :=
  ⟨(key K x).out⁻¹*x,QuotientGroup.eq.mp (Quotient.out_eq (key K x))⟩

lemma reconstruct (x : G) : (key K x).out * (coord K x).val = x := by
  simp [coord]

lemma key_mul (q : G ⧸ K) (k : K) : key K (q.out*k.val) = q := by
  have h : key K q.out = key K (q.out*k.val) := QuotientGroup.eq.mpr
    (by rw [inv_mul_cancel_left]; exact k.property)
  exact h.symm.trans (Quotient.out_eq q)

lemma coord_mul (q : G ⧸ K) (k : K) : coord K (q.out*k.val) = k := by
  apply Subtype.ext
  change (key K (q.out*k.val)).out⁻¹*(q.out*k.val) = k.val
  rw [key_mul,inv_mul_cancel_left]

lemma factor (z x y : G) (q r : G ⧸ K)
    (hq : key K (y*z⁻¹) = q) (hr : key K (x*q.out) = r) :
    x*y = r.out * ((coord K (x*q.out) * coord K (y*z⁻¹) : K) : G) * z := by
  have he := reconstruct K (y*z⁻¹)
  have hf := reconstruct K (x*q.out)
  rw [hq] at he
  rw [hr] at hf
  rw [Subgroup.coe_mul,← mul_assoc,hf,mul_assoc x,he,mul_assoc x,inv_mul_cancel_right]

def join (z : G) (F : (G ⧸ K) → K → Bool) (w : G) :=
  F (key K (w*z⁻¹)) (coord K (w*z⁻¹))

lemma join_apply (z : G) (F : (G ⧸ K) → K → Bool) (q : G ⧸ K) (k : K) :
    join K z F (q.out*k.val*z) = F q k := by
  rw [join,mul_inv_cancel_right,key_mul,coord_mul]

variable [Fintype G]

lemma card_key : Fintype.card (G ⧸ K) = K.index := by
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]

lemma rank_join (z : G) (F : (G ⧸ K) → K → Bool) {k : ℕ}
    (hf : ∀ q, (productMatrix (F q)).rank ≤ k) :
    (productMatrix (join K z F)).rank ≤ K.index^2 * k := by
  let M := productMatrix (join K z F)
  let A (q r : G ⧸ K) := univ.filter fun x => key K (x*q.out) = r
  let B (q : G ⧸ K) := univ.filter fun y => key K (y*z⁻¹) = q
  have hloc (q r : G ⧸ K) : rankOn M (A q r) (B q) ≤ k := by
    let α (x : A q r) := coord K (x.val*q.out)
    let β (y : B q) := coord K (y.val*z⁻¹)
    have he : M.submatrix (fun x : A q r => x.val) (fun y : B q => y.val) =
        (productMatrix (F r)).submatrix α β := by
      ext x y
      change sign (join K z F (x.val*y.val)) = sign (F r (α x * β y))
      rw [factor K z x.val y.val q r (mem_filter.mp y.property).2 (mem_filter.mp x.property).2,
        join_apply]
    unfold rankOn
    rw [he]
    exact ((productMatrix (F r)).rank_submatrix_le _ _).trans (hf r)
  have hc (q : G ⧸ K) : rankOn Mᵀ (B q) univ ≤ K.index*k := by
    rw [rankOn_transpose]
    refine (rankOn_cover M univ (A q) (fun _ => B q) ?_ (fun _ _ => Subset.rfl)).trans ?_
    · intro x hx
      exact mem_biUnion.mpr ⟨key K (x*q.out),mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact (sum_le_sum (fun r _ => hloc q r)).trans_eq
      (by rw [sum_const,smul_eq_mul,card_univ,card_key])
  change M.rank ≤ _
  rw [← rankOn_univ,← rankOn_transpose]
  refine (rankOn_cover Mᵀ univ B (fun _ => univ) ?_ (fun _ _ => Subset.rfl)).trans ?_
  · intro y hy
    exact mem_biUnion.mpr ⟨key K (y*z⁻¹),mem_univ _,mem_filter.mpr ⟨hy,rfl⟩⟩
  exact (sum_le_sum (fun q _ => hc q)).trans_eq
    (by rw [sum_const,smul_eq_mul,card_univ,card_key,pow_two,mul_assoc])

end LogRank.Fractional.Cosets
