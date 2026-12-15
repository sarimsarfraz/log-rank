module
public import LogRank.SimpleDegree.Exceptional.Ree.Conjugation

/-! The 26-dimensional quotient of the invariant space inside the endomorphism algebra. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


open Sparse

structure Intertwines (g h : Mat F) : Prop where
  low : ∀ v : I → F, g * pack base v = pack base (g *ᵥ v) * g
  high : ∀ v : I → F, ∃ w : I → F,
    g * pack raised v = (pack raised (h *ᵥ v) + pack base w) * g

lemma Intertwines.one : Intertwines (1 : Mat F) 1 where
  low v := by simp
  high v := ⟨0,by simp [pack]⟩

lemma Intertwines.mul {a b c d : Mat F} (x : Intertwines a b) (y : Intertwines c d) :
    Intertwines (a*c) (b*d) where
  low v := by
    rw [mul_assoc,y.low,← mul_assoc,x.low,mulVec_mulVec,mul_assoc]
  high v := by
    obtain ⟨u,hu⟩ := y.high v
    obtain ⟨w,hw⟩ := x.high (d *ᵥ v)
    refine ⟨w + a *ᵥ u,?_⟩
    rw [mul_assoc,hu,← mul_assoc,mul_add,hw,x.low,← add_mul,add_assoc,
      ← pack_add,mulVec_mulVec,mul_assoc]

variable [CharP F 2]

lemma step_intertwines (i : R) (t : F) :
    Intertwines (step i t) (step (mate i) (power i t)) where
  low v := by
    rw [pack_mulVec,pack,Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_smul_comm,base_step,smul_mul_assoc]
  high v := by
    refine ⟨(t • eval F (extra i)) *ᵥ v,?_⟩
    rw [pack_mulVec,pack_mulVec,pack,Matrix.mul_sum,← sum_add_distrib,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_smul_comm,raised_step,← smul_add,smul_mul_assoc]

lemma extract_base (i j : I) : probe (testRows i) (eval F (base j)) = 0 := by
  have h := coord_valid i j
  simp only [coordTest,Bool.and_eq_true,beq_iff_eq] at h
  rw [probe_eval,CharP.cast_eq_mod F 2,h.1,Nat.cast_zero]

lemma extract_raised (i j : I) :
    probe (testRows i) (eval F (raised j)) = if i = j then 1 else 0 := by
  have h := coord_valid i j
  simp only [coordTest,Bool.and_eq_true,beq_iff_eq] at h
  rw [probe_eval,CharP.cast_eq_mod F 2,h.2]
  simp

lemma extract (i : I) (v w : I → F) :
    probe (testRows i) (pack raised v + pack base w) = v i := by
  simp [pack,map_sum,extract_base,extract_raised]

lemma Intertwines.unique {g : Mat F} (h : Intertwines 1 g) : g = 1 := by
  ext i j
  obtain ⟨w,hw⟩ := h.high (Pi.single j 1)
  rw [one_mul,mul_one,mulVec_single_one] at hw
  have he := extract i (g.col j) w
  rw [← hw,pack_single,one_smul,extract_raised] at he
  simpa [Matrix.one_apply] using he.symm

end LogRank.Exceptional.Ree

