module
public import LogRank.SimpleDegree.Exceptional.Ree.Tests
public import LogRank.SimpleDegree.Exceptional.LargeReeModel

/-! The signed simple-root matrices intertwine the two 26-dimensional spaces. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [CharP F 2]


open Sparse

omit [CharP F 2] in
private lemma polynomial {P Q S M N : Mat F} (t : F)
    (h₁ : P*S = S*P + M) (h₂ : Q*S = S*Q + M*P + N)
    (h₃ : M*Q + N*P = 0) (h₄ : N*Q = 0) :
    (1 + t • P + t^2 • Q) * S =
      (S + t • M + t^2 • N) * (1 + t • P + t^2 • Q) := by
  calc
    _ = S + t • (S*P + M) + t^2 • (S*Q + M*P + N) +
          t^3 • (M*Q + N*P) + t^4 • (N*Q) := by
      simp only [add_mul,one_mul,smul_mul_assoc,h₁,h₂,h₃,h₄,smul_zero,add_zero]
    _ = _ := by
      have h31 : t*t^2 = t^3 := (pow_succ' t 2).symm
      have h32 : t^2*t = t^3 := (pow_succ t 2).symm
      have h4 : t^2*t^2 = t^4 := (pow_add t 2 2).symm
      simp only [add_mul,mul_add,mul_one,smul_add,smul_mul_assoc,mul_smul_comm,
        smul_smul,← sq t,h31,h32,h4]
      abel

lemma conjugation {i : R} {S M N : Rows} (t : F)
    (h : valid (first i) (second i) S M N = true) :
    step i t * eval F S = (eval F S + t • eval F M + t^2 • eval F N) * step i t := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  apply polynomial
  · simpa only [eval_prod,eval_append] using checked_eq F h₁
  · simpa only [eval_prod,eval_append] using checked_eq F h₂
  · simpa only [eval_prod,eval_append] using checked_zero F h₃
  · simpa only [eval_prod] using checked_zero F h₄

omit [CharP F 2] in
lemma expand (B : I → Rows) (P Q : Rows) (t : F) (j : I) :
    pack B ((1 + t • eval F P + t^2 • eval F Q).col j) =
    eval F (B j) + t • eval F (select B P j) + t^2 • eval F (select B Q j) := by
  have he : (1 : Mat F).col j = Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · simp [hk]
    simp [hk]
  change pack B ((1:Mat F).col j + t • (eval F P).col j + t^2 • (eval F Q).col j) = _
  rw [he,pack_add,pack_add,pack_single,one_smul,pack_smul,pack_smul,eval_select,eval_select]

lemma base_step (i : R) (t : F) (j : I) :
    step i t * eval F (base j) = pack base ((step i t).col j) * step i t := by
  rw [conjugation t (base_valid i j)]
  unfold step
  rw [expand]

lemma mate_step (i : R) (t : F) :
    step (mate i) (power i t) = 1 + t • eval F (mateFirst i) + t^2 • eval F (mateSecond i) := by
  have hn : short i = true → second (mate i) = [] := by fin_cases i <;> decide
  by_cases hi : short i = true
  · simp [step,power,hi,hn hi,mateFirst,mateSecond,frobenius_def]
  simp [step,power,hi,mateFirst,mateSecond]

lemma raised_step (i : R) (t : F) (j : I) :
    step i t * eval F (raised j) =
    (pack raised ((step (mate i) (power i t)).col j) +
       pack base ((t • eval F (extra i)).col j)) * step i t := by
  rw [conjugation t (raised_valid i j),eval_append,mate_step,expand]
  have he : (t • eval F (extra i)).col j = t • (eval F (extra i)).col j := rfl
  rw [he,pack_smul,← eval_select base,smul_add]
  congr 1
  abel

end LogRank.Exceptional.Ree
