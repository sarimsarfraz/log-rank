module
public import LogRank.PrivateWalk.Dictionary
public import LogRank.PrivateWalk.EquivalenceSpec
public import LogRank.Ordered.Equivalence

/-! Private walks and the unrestricted log-rank conjecture. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


open Switching
variable {f : X → Y → Bool} {b₀ : ℕ}

def castList (L : List (I × ℤ)) : List (I × ℝ) := L.map fun z => (z.1,(z.2:ℝ))

theorem cast_value (D : I → X → Bool) (x : X) (L : List (I × ℤ)) :
    value D x (castList L) = ((value D x L : ℤ) : ℝ) := by
  simp only [value,castList,List.map_map,Int.cast_list_sum]
  congr 2
  funext z
  simp

theorem cast_height (D : I → X → Bool) (L : Y → List (I × ℤ))
    (h : ∀ x y j, -(b₀:ℤ) ≤ value D x ((L y).take j) ∧ value D x ((L y).take j) ≤ b₀) :
    bounded D (castList ∘ L) (2*b₀+1) := by
  intro x y
  let J := Icc (-(b₀:ℤ)) (b₀:ℤ)
  have hj : J.card = 2*b₀+1 := by unfold J; rw [Int.card_Icc]; omega
  refine le_trans (card_le_card (t := J.image (Int.cast : ℤ → ℝ)) ?_) (card_image_le.trans hj.le)
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨_,mem_Icc.mpr (h x y j),?_⟩
  rw [← cast_value,Function.comp_apply,castList,List.map_take]
  rfl

theorem SignedWalk.weighted (h : SignedWalk f b₀ d) : WeightedWalk f (2*b₀+1) d := by
  obtain ⟨R,D,L,hd,_,hh,he⟩ := h
  refine ⟨R,D,castList ∘ L,hd,cast_height D L hh,fun x y => ?_⟩
  simp [cast_value,he,bit]

theorem WeightedWalk.protocol [Fintype X] [Fintype Y] (h : WeightedWalk f k d) :
    Protocol f (constant k*d^(max 2 k)+1) := by
  obtain ⟨R,D,L,hd,hh,he⟩ := h
  have hp := polynomial_cost D L hh
  rw [Fintype.card_fin] at hp
  have hc := hp.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
  have ht := (hc.map (fun z _ => decide (z = 1))).announce
  have ha : (fun x y => decide (value D x (L y) = 1)) = f := by
    funext x y
    rw [he]
    cases f x y <;> norm_num [bit]
  rwa [ha] at ht

/-- An exact one-cover supplies a positive word of height at most one. -/
theorem signed_of_partition (h : DisjointOnes f m) (hm : m ≤ 2^d)
    (hd : d+2 ≤ n) : SignedWalk f 1 n := by
  obtain ⟨a,b,he⟩ := h
  let D : Fin m → X → Bool := fun i => a i
  let J (y : Y) := (List.finRange m).filter fun (i : Fin m) => b i.val y
  let L (y : Y) := (J y).map fun i => (i,(1:ℤ))
  have hv (x : X) (y : Y) : value D x (L y) = if f x y then 1 else 0 := by
    have hj : (J y).Nodup := (List.nodup_finRange _).filter _
    unfold value L
    rw [List.map_map,← List.sum_toFinset _ hj]
    unfold J D
    rw [List.toFinset_filter,List.toFinset_finRange,sum_filter]
    have hh := congrArg (Nat.cast : ℕ → ℤ) (he x y)
    rw [← Fin.sum_univ_eq_sum_range,Nat.cast_sum] at hh
    convert hh using 1
    · apply sum_congr rfl
      intro i _
      cases ha : a i x <;> cases hb : b i y <;> simp [ha]
    · split <;> simp
  have hpos (y : Y) (z : Fin m × ℤ) (hz : z ∈ L y) : z.2 = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rfl
  refine ⟨m,D,L,?_,fun y z hz => Or.inl (hpos _ _ hz),?_,hv⟩
  · apply le_trans _ hd
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have : 0 < 2^d := by positivity
    omega
  intro x y j
  let g (z : Fin m × ℤ) := if D z.1 x then z.2 else 0
  have hp : ∀ z ∈ (L y).map g, 0 ≤ z := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    simp [g,hpos y a ha]
    split <;> decide
  have hj := (List.take_sublist j (L y)).map g
  have hl : 0 ≤ value D x ((L y).take j) := List.sum_nonneg (fun z hz => hp z (hj.subset hz))
  have hu : value D x ((L y).take j) ≤ value D x (L y) := hj.sum_le_sum hp
  rw [hv] at hu
  split at hu <;> omega

theorem signed_of_logrank : Conjecture → SignedConjecture := by
  rintro ⟨C,p,h⟩
  refine ⟨1,C+2,p,?_⟩
  intro X Y _ _ f
  obtain ⟨m,hm,hp⟩ := partition (h f)
  apply signed_of_partition hp hm
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  have hh := Nat.one_le_pow p _ hb
  rw [add_mul]
  omega

theorem weighted_of_signed : SignedConjecture → WeightedConjecture := by
  rintro ⟨B,C,p,h⟩
  exact ⟨2*B+1,C,p,fun f => (h f).weighted⟩

theorem logrank_of_weighted : WeightedConjecture → Conjecture := by
  rintro ⟨k,C,p,h⟩
  refine ⟨constant k*C^(max 2 k)+1,p*(max 2 k),?_⟩
  intro X Y _ _ f
  apply (h f).protocol.mono
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  rw [mul_pow C,← pow_mul _ p,← mul_assoc,add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ hb) _

theorem weighted_iff : Conjecture ↔ WeightedConjecture :=
  ⟨fun h => weighted_of_signed (signed_of_logrank h),logrank_of_weighted⟩

theorem signed_iff : Conjecture ↔ SignedConjecture :=
  ⟨signed_of_logrank,fun h => logrank_of_weighted (weighted_of_signed h)⟩

theorem sign_signed_iff : SignConjecture ↔ SignedConjecture :=
  Switching.sign_iff.trans signed_iff

end LogRank.PrivateWalk
