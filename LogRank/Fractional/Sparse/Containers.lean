module
public import LogRank.Fractional.Sparse.SlotBound

/-!
# Coverage outside the proper cuts

Representations of a product outside all proper cuts use only
containers containing the entire current frame. As a result all their
shifts belong to D⁻¹a. This set has size at most 2N/δ even if the
current frame has very small image.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin Cosets
open scoped Classical

variable {G L : Type} [Group G] [Group L]
variable {A B X D : Finset G} {N δ : ℝ}

def container (K : Subgroup G) (q : (G ⧸ K) × (G ⧸ K)) : Frame G K :=
  ⟨K.subtype,Subtype.val_injective,q.1.out,q.2.out⁻¹⟩

lemma container_eval (K : Subgroup G) (a b : G) :
    a*b = (container K (key K a,key K b⁻¹)).eval (coord K a * (coord K b⁻¹)⁻¹) := by
  change a*b = (key K a).out * ((coord K a * (coord K b⁻¹)⁻¹ : K) : G) * (key K b⁻¹).out⁻¹
  rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,reconstruct,mul_assoc,
    ← mul_inv_rev,reconstruct,inv_inv]

lemma inside_row (C : Frame G L) (K : Subgroup G) (q : (G ⧸ K) × (G ⧸ K))
    (hc : C.Inside (container K q)) (x : L) :
    ∃ k : K, C.row x = q.1.out * k.val * q.1.out⁻¹ * C.a := by
  obtain ⟨u,hu⟩ := hc x
  obtain ⟨v,hv⟩ := hc 1
  have he : C.row x = C.eval x * (C.eval 1)⁻¹ * C.a := by
    simp only [Frame.row,Frame.eval,map_one]
    group
  refine ⟨u*v⁻¹,?_⟩
  rw [he,hu,hv]
  change q.1.out * u.val * q.2.out⁻¹ * (q.1.out * v.val * q.2.out⁻¹)⁻¹ * C.a = _
  rw [Subgroup.coe_mul,Subgroup.coe_inv]
  group

def shifts (D : Finset G) (C : Frame G L) := D.image fun a => a⁻¹*C.a

lemma shift_mem (C : Frame G L) {a b : G} (ha : a ∈ D)
    (hc : C.Inside (container (period D) (key (period D) a,key (period D) b⁻¹))) (x : L) :
    a⁻¹ * C.row x ∈ shifts D C := by
  let K := period D
  obtain ⟨u,hu⟩ := inside_row C K _ hc x
  let i := (key K a).out
  change C.row x = i * u.val * i⁻¹ * C.a at hu
  let k := coord K a
  refine mem_image.mpr ⟨i*((u⁻¹*k : K):G),full_row ha _,?_⟩
  have he : i*k.val = a := reconstruct K a
  change (i*((u⁻¹*k : K):G))⁻¹*C.a = a⁻¹*C.row x
  rw [hu,Subgroup.coe_mul,Subgroup.coe_inv,← he]
  group

def coverage (δ : ℝ) := δ^2/2

lemma coverage_pos (hd : 0 < δ) : 0 < coverage δ := by unfold coverage; positivity

lemma coverage_le (hd : 0 < δ) (hu : δ ≤ 1) : coverage δ ≤ δ := by
  unfold coverage
  nlinarith

theorem ProfileData.covers (hp : ProfileData A B X D N δ) (h : Popular A B N δ) :
    Covers A B (container (period D)) (slots (period D) A B) (coverage δ) := by
  intro U _ _ C
  let K := period D
  let J := slots K A B
  have hd := h.pos
  have hs : (shifts D C).Nonempty := (h.left.mono hp.contains).image _
  refine ⟨shifts D C,hs,fun z hz hn => ⟨?_,?_⟩⟩
  · have he : ((shifts D C).card:ℝ) ≤ (D.card:ℝ) := Nat.cast_le.mpr card_image_le
    refine (mul_le_mul_of_nonneg_left he (coverage_pos hd).le).trans ?_
    refine le_trans ?_ (h.many _ ((C.mem_pull _ _).mp hz))
    unfold coverage
    linarith only [mul_le_mul_of_nonneg_left hp.small hd.le]
  intro p hrep x
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_representations.mp hrep
  let q := (key K p.1,key K p.2⁻¹)
  have hq : q ∈ J := mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
  have hm : C.Meets (container K q) z :=
    ⟨_,he.symm.trans (container_eval K p.1 p.2)⟩
  exact shift_mem C (hp.contains ha) (Frame.containing hq hn hm) x

variable [Fintype G]

theorem sparse_protocol (h : Popular A B N δ) {r b : ℕ} (hr : 1 ≤ r)
    {f : G → Bool} (hrk : rankOn (productMatrix f) A B ≤ r)
    (hb : Budget G (2*rankCap r (coverage δ)) b) :
    Protocol (fun x : A => fun y : B => f (x.val*y.val))
      (b + (coverCap δ+1)*levelCost r (coverCap δ) δ (coverage δ)) := by
  obtain ⟨X,D,hp⟩ := profile_exists h
  exact protocol h (coverCap_pos h.pos) (slot_bound h hp) hr hrk (coverage_pos h.pos)
    (coverage_le h.pos h.one) (hp.covers h) hb

end LogRank.Fractional.Sparse
