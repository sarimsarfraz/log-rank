module
public import LogRank.Ordered
public import LogRank.Ordered.Partition
public import LogRank.Switching.Rank

/-! Two exact characterizations of unrestricted log-rank. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}


open Switching
variable {f : X → Y → Bool}

theorem realization_of_protocol (h : Protocol f n) : Realization f 2 (n+3) := by
  obtain ⟨m,hm,hp⟩ := partition h
  exact hp.realization hm

theorem Realization.mono (h : Realization f k d) (hd : d ≤ n) :
    Realization f k n := by
  obtain ⟨m,c,s,hm,hh⟩ := h
  exact ⟨m,c,s,hm.trans hd,hh⟩

variable [Fintype X] [Fintype Y]

theorem Realization.protocol (h : Realization f k d) :
    Protocol f ((8192*d^3)^(k-1)+1) := by
  obtain ⟨m,c,s,hd,h₀,hs,hh,he⟩ := h
  have ha : ∀ x y, decide (s m x y - s 0 x y = 1) = f x y := by
    intro x y
    rw [h₀, sub_zero, he]
    cases f x y <;> norm_num [bit]
  have hb := boolean (s := s) (k := k) (c := c) hs hh (fun z _ => decide (z = 1)) ha
  exact hb.mono (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left hd 3)) _) _)

theorem partition_of_logrank : Conjecture → PartitionConjecture := by
  rintro ⟨C,p,h⟩
  exact ⟨C,p,fun f => partition (h f)⟩

theorem bounded_height_of_partition : PartitionConjecture → BoundedHeightConjecture := by
  rintro ⟨C,p,h⟩
  refine ⟨2,C+3,p,?_⟩
  intro X Y _ _ f
  obtain ⟨m,hm,hp⟩ := h f
  apply (hp.realization hm).mono
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  have hh := Nat.one_le_pow p _ hb
  rw [add_mul]
  omega

theorem logrank_of_bounded_height : BoundedHeightConjecture → Conjecture := by
  rintro ⟨k,C,p,h⟩
  refine ⟨(8192*C^3)^(k-1)+1,p*3*(k-1),?_⟩
  intro X Y _ _ f
  apply (h f).protocol.mono
  have hb : 1 ≤ Nat.clog 2 (2+Switching.rank f) := Nat.clog_pos (by decide) (by omega)
  rw [mul_pow C,← pow_mul _ p,← mul_assoc,mul_pow,← pow_mul _ (p*3),add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ hb) _

theorem partition_iff : Conjecture ↔ PartitionConjecture :=
  ⟨partition_of_logrank, fun h => logrank_of_bounded_height (bounded_height_of_partition h)⟩

theorem bounded_height_iff : Conjecture ↔ BoundedHeightConjecture :=
  ⟨fun h => bounded_height_of_partition (partition_of_logrank h), logrank_of_bounded_height⟩

theorem sign_iff_bounded_height : SignConjecture ↔ BoundedHeightConjecture :=
  Switching.sign_iff.trans bounded_height_iff

end LogRank.Ordered
