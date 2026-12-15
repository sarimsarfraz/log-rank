module
public import LogRank.SimpleDegree.Exceptional.Ree.Sparse

/-! Converting sparse matrix action certificates to ordinary basis expansions. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


namespace Sparse

def select (B : I → Rows) (s : Rows) (j : I) : Rows :=
  s.flatMap fun p => if p.2 = j then B p.1 else []

def hits (s t : Rows) : ℕ :=
  ((s.flatMap fun p => t.filter (· == p))).length

variable {F : Type} [Field F]

def pack (B : I → Rows) (v : I → F) : Mat F :=
  ∑ i : I, v i • eval F (B i)

lemma pack_add (B : I → Rows) (u v : I → F) :
    pack B (u+v) = pack B u + pack B v := by
  simp [pack,add_smul,sum_add_distrib]

lemma pack_smul (B : I → Rows) (t : F) (v : I → F) :
    pack B (t • v) = t • pack B v := by
  simp [pack,Finset.smul_sum,smul_smul]

lemma pack_single (B : I → Rows) (j : I) (t : F) :
    pack B (Pi.single j t) = t • eval F (B j) := by
  rw [pack,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  simp

def probe (s : Rows) : Mat F →ₗ[F] F where
  toFun M := (s.map fun p => M p.1 p.2).sum
  map_add' _ _ := by simp [List.sum_map_add]
  map_smul' t M := by
    change (s.map fun p => (t • M) p.1 p.2).sum = t • (s.map fun p => M p.1 p.2).sum
    induction s with
    | nil => simp
    | cons p s ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,smul_add,Matrix.smul_apply]

lemma probe_single (s : Rows) (p : Entry) :
    probe s (Matrix.single p.1 p.2 (1:F)) = ((s.filter (· == p)).length:F) := by
  change (s.map fun q => Matrix.single p.1 p.2 (1:F) q.1 q.2).sum = _
  induction s with
  | nil => simp
  | cons q s ih =>
    by_cases h : q = p
    · subst q
      simpa [add_comm] using congrArg ((1:F) + ·) ih
    have h' : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun a => h (Prod.ext a.1.symm a.2.symm)
    rw [List.map_cons,List.sum_cons,ih]
    simp [h,h']

lemma probe_eval (s t : Rows) : probe t (eval F s) = (hits s t : F) := by
  unfold hits
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [eval_cons,map_add,ih,probe_single,List.flatMap_cons,List.length_append,Nat.cast_add]

lemma eval_select (B : I → Rows) (s : Rows) (j : I) :
    eval F (select B s j) = pack B ((eval F s).col j) := by
  unfold select
  induction s with
  | nil => simp [pack]
  | cons p s ih =>
    rw [List.flatMap_cons,eval_append,eval_cons,ih]
    have he : (Matrix.single p.1 p.2 (1:F) + eval F s).col j =
        (Matrix.single p.1 p.2 (1:F)).col j + (eval F s).col j := rfl
    rw [he,pack_add]
    congr 1
    by_cases hj : p.2 = j
    · have hp : (Matrix.single p.1 p.2 (1:F)).col j = Pi.single p.1 1 := by
        ext k
        by_cases hk : k = p.1
        · simp [hj,hk]
        simp [hk,Ne.symm hk,hj]
      rw [hp,pack_single]
      simp [hj]
    simp [hj,pack]

lemma pack_mulVec (B : I → Rows) (M : Mat F) (v : I → F) :
    pack B (M *ᵥ v) = ∑ j : I, v j • pack B (M.col j) := by
  simp only [pack,mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,
    Matrix.col_apply,smul_smul]
  rw [sum_comm]
  simp_rw [mul_comm _ (v _)]

end Sparse
end LogRank.Exceptional.Ree
