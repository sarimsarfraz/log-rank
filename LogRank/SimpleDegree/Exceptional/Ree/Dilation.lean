module
public import LogRank.SimpleDegree.Exceptional.Ree.Fold

/-! A full set of distinct dilations in the large Ree fixed group. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [CharP F 2] [Finite F] {m : ℕ} (hq : Nat.card F = 2^(2*m+1))


open Sparse

omit [Finite F] [CharP F 2] in
lemma entry (s : Rows) : eval F s 0 1 = (hits s [(0,1)] : F) := by
  simpa [probe] using (probe_eval (F := F) s [(0,1)])

omit [Finite F] [CharP F 2] in
lemma detect {i j : R} (ho : (i = 0 ∧ j = 3) ∨ (i = 4 ∧ j = 7)) (t u : F) :
    (step i t * step j u) 0 1 = if i = 0 then t else 0 := by
  have h : second j = [] ∧ hits (first i) [(0,1)] = (if i = 0 then 1 else 0) ∧
      hits (second i) [(0,1)] = 0 ∧ hits (first j) [(0,1)] = 0 ∧
      hits (prod (first i) (first j)) [(0,1)] = 0 ∧
      hits (prod (second i) (first j)) [(0,1)] = 0 := by
    rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [step,h₁,eval_nil,smul_zero,add_zero,mul_add,add_mul,mul_one,one_mul,
    smul_mul_assoc,mul_smul_comm,← eval_prod,Matrix.add_apply,Matrix.smul_apply,
    entry,h₂,h₃,h₄,h₅,h₆]
  by_cases hi : i = 0 <;> simp [hi]

theorem upper_injective : Function.Injective (upper hq) := by
  intro x y he
  have h := congrArg (fun g : largeReeGroup F m => g.val.val 0 1) he
  change (step 0 x * step 3 (twist m 0 x)) 0 1 =
    (step 0 y * step 3 (twist m 0 y)) 0 1 at h
  simpa only [detect (.inl ⟨rfl,rfl⟩),ite_true] using h

lemma upper_ne_lower : upper hq 1 ≠ lower hq 1 := by
  intro he
  have h := congrArg (fun g : largeReeGroup F m => g.val.val 0 1) he
  change (step 0 (1:F) * step 3 (twist m 0 (1:F))) 0 1 =
    (step 4 (1:F) * step 7 (twist m 0 (1:F))) 0 1 at h
  simp [detect (.inl ⟨rfl,rfl⟩),detect (.inr ⟨rfl,rfl⟩)] at h

lemma upper_self (x : F) : upper hq x * upper hq x = 1 := by
  rw [← upper_add,CharTwo.add_self_eq_zero,upper_zero]

lemma lower_self (x : F) : lower hq x * lower hq x = 1 := by
  rw [← lower_add,CharTwo.add_self_eq_zero,lower_zero]

theorem upper_not_central : upper hq 1 ∉ center (largeReeGroup F m) := by
  intro h
  have hc := mem_center_iff.mp h (lower hq 1)
  have he := fold_rank_one hq (one_ne_zero (α := F)) 1
  rw [inv_one,one_pow,one_mul,← hc,mul_assoc,upper_self,mul_one,
    hc,mul_assoc,lower_self,mul_one] at he
  exact upper_ne_lower hq he.symm

def word (c : F) := upper hq c * lower hq c⁻¹ * upper hq c

lemma word_self (c : F) : word hq c * word hq c = 1 := by
  rw [word,← mul_assoc,← mul_assoc,mul_assoc _ (upper hq c) (upper hq c),upper_self,mul_one,
    mul_assoc _ (lower hq c⁻¹) (lower hq c⁻¹),lower_self,mul_one,upper_self]

lemma word_lower {c : F} (hc : c ≠ 0) (t : F) :
    word hq c * lower hq t = upper hq (c^2*t) * word hq c := by
  have hcomm : upper hq c * upper hq (c^2*t) = upper hq (c^2*t) * upper hq c := by
    rw [← upper_add,← upper_add,add_comm]
  calc
    _ = upper hq c * (lower hq c⁻¹ * (upper hq c * lower hq t * upper hq c)) *
          upper hq c := by simp only [word,mul_assoc,upper_self,mul_one]
    _ = _ := by
      rw [fold_rank_one hq hc,← mul_assoc (lower hq c⁻¹),← mul_assoc (lower hq c⁻¹),
        lower_self,one_mul,← mul_assoc,hcomm]
      simp only [word,mul_assoc]

def diagonal (c : Fˣ) := word hq 1 * word hq c.val

lemma move_upper (c : Fˣ) (t : F) :
    upper hq t * diagonal hq c = diagonal hq c * upper hq (c.val^2*t) := by
  have h1 := word_lower hq (one_ne_zero (α := F)) t
  rw [one_pow,one_mul] at h1
  have h2 : lower hq t * word hq c.val = word hq c.val * upper hq (c.val^2*t) := by
    have he := word_lower hq c.ne_zero t
    apply mul_left_cancel (a := word hq c.val)
    rw [← mul_assoc,he,mul_assoc,word_self,mul_one,← mul_assoc,word_self,one_mul]
  rw [diagonal,← mul_assoc,← h1,mul_assoc,h2,mul_assoc]

omit [Finite F] in
lemma square_injective : Function.Injective (fun c : Fˣ => c.val^2) :=
  fun _ _ h => Units.ext ((frobenius F 2).injective h)

/-- The graph-field involution exchanges genuinely different root groups,
even at the smallest possible field order. -/
theorem graphAut_ne_one : graphAut hq ≠ 1 := by
  intro he
  have h := graphAut_root hq 0 1
  rw [he,map_one] at h
  have hw := congrArg (fun z : four F => z.val.val 0 1) h
  change step 0 (1:F) 0 1 = step 3 (1:F) 0 1 at hw
  have hx := detect (.inl ⟨rfl,rfl⟩) (1:F) (0:F)
  have hy := detect (.inl ⟨rfl,rfl⟩) (0:F) (1:F)
  simp [step_zero] at hx hy
  exact one_ne_zero (hx.symm.trans (hw.trans hy))

end LogRank.Exceptional.Ree
