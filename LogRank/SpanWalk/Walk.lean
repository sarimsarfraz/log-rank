module
public import LogRank.SpanWalk.WalkSpec
public import LogRank.SpanWalk.Cost

/-! Equivalence via walks of unrestricted length and restricted span. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


open Switching
variable {f : X → Y → Bool}

theorem BooleanWalk.realization (h : BooleanWalk f d) : SpanRealization f 2 d := by
  obtain ⟨m,s,hd,h₀,hs,hb,he⟩ := h
  refine ⟨m,1,s,hd,h₀,?_,?_,he⟩
  · intro i hi
    obtain ⟨a,b,σ,hi'⟩ := hs i hi
    simp_rw [hi']
    exact .alice a (fun v _ y => if v && b y then sign σ else 0) 0
      (fun v => .leaf (fun y => if v && b y then sign σ else 0) 0)
  intro x y
  suffices ((Icc 0 m).image fun i => s i x y) ⊆ ({0,1} : Finset ℝ) by
    exact (card_le_card this).trans (by simp)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  simpa using hb j (mem_Icc.mp hj).2 x y

theorem walk (h : DisjointOnes f m) (hm : m ≤ 2^d) (hd : d+3 ≤ n) : BooleanWalk f n := by
  obtain ⟨a,b,he⟩ := h
  let u : ℕ → X → Y → ℕ := fun j x y => ∑ i ∈ range j, if a i x && b i y then 1 else 0
  let s : ℕ → X → Y → ℝ := fun j x y => ↑(u j x y)
  refine ⟨m,s,?_,?_,?_,?_,?_⟩
  · have hp : 0 < 2^d := by positivity
    have hs := width_le_length s m
    have hc : Nat.clog 2 (2+width s m) ≤ d+2 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]
      omega
    omega
  · intro x y
    simp [s,u]
  · intro i _
    refine ⟨a i,b i,true,fun x y => ?_⟩
    unfold s u
    rw [sum_range_succ,Nat.cast_add,add_sub_cancel_left]
    split <;> simp [sign]
  · intro i hi x y
    have hle : u i x y ≤ u m x y := sum_le_sum_of_subset (range_mono hi)
    have hu : u m x y ≤ 1 := by
      unfold u
      rw [he]
      split <;> decide
    have : u i x y = 0 ∨ u i x y = 1 := by omega
    rcases this with hh|hh <;> simp [s,hh]
  intro x y
  unfold s u bit
  rw [he]
  split <;> simp

theorem walk_of_logrank : Conjecture → WalkConjecture := by
  rintro ⟨C,p,h⟩
  refine ⟨C+3,p,?_⟩
  intro X Y _ _ f
  obtain ⟨m,hm,hp⟩ := partition (h f)
  apply walk hp hm
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  have hh := Nat.one_le_pow p _ hb
  rw [add_mul]
  omega

theorem dimension_of_walk : WalkConjecture → DimensionConjecture := by
  rintro ⟨C,p,h⟩
  exact ⟨2,C,p,fun f => (h f).realization⟩

theorem SpanRealization.protocol [Fintype X] [Fintype Y] (h : SpanRealization f k d) :
    Protocol f (constant k*d^(max 2 k+1)+1) := by
  obtain ⟨m,c,s,hd,h₀,hs,hk,he⟩ := h
  have hh := (polynomial_cost hs (narrow s m) h₀ hk).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
  have ht := (hh.map (fun z _ => decide (z = 1))).announce
  have ha : (fun x y => decide (s m x y = 1)) = f := by
    funext x y
    rw [he]
    cases f x y <;> norm_num [bit]
  rwa [ha] at ht

theorem logrank_of_dimension : DimensionConjecture → Conjecture := by
  rintro ⟨k,C,p,h⟩
  refine ⟨constant k*C^(max 2 k+1)+1,p*(max 2 k+1),?_⟩
  intro X Y _ _ f
  apply (h f).protocol.mono
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  rw [mul_pow C,← pow_mul _ p,← mul_assoc,add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ hb) _

theorem dimension_iff : Conjecture ↔ DimensionConjecture :=
  ⟨fun h => dimension_of_walk (walk_of_logrank h),logrank_of_dimension⟩

theorem walk_iff : Conjecture ↔ WalkConjecture :=
  ⟨walk_of_logrank,fun h => logrank_of_dimension (dimension_of_walk h)⟩

theorem sign_walk_iff : SignConjecture ↔ WalkConjecture :=
  Switching.sign_iff.trans walk_iff

end LogRank.SpanWalk
