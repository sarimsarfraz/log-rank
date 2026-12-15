module
public import LogRank.QueryAudit.Signs

/-! The three challenges restated using real signs and actual minimum decision costs. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

def Xor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → ℝ),
    (∀ x, f x = -1 ∨ f x = 1) → (PDT f : ℝ) ≤ C * (walshCount f : ℝ)^ε

def Abelian : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℝ),
      (∀ x, f x = -1 ∨ f x = 1) →
      (CDT f : ℝ) ≤ C * (spectrum f : ℝ)^ε ∧ comm f ≤ 2 * CDT f ∧
      (comm f : ℝ) ≤ 2 * C * ((Matrix.of fun x y => f (x+y)).rank : ℝ)^ε

def Lift : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → ℝ),
    (∀ x, f x = -1 ∨ f x = 1) →
    (PDT f : ℝ) ≤ C * ((comm f : ℝ) + 1) * Real.log (2 * (walshCount f : ℝ))^4

lemma is_sign {X : Type} (f : X → Bool) (x : X) : sign (f x) = -1 ∨ sign (f x) = 1 := by
  cases h : f x <;> simp [sign]

theorem xor_iff : XorSubpower ↔ Xor := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,H⟩ := h ε hε
    refine ⟨C,hC,fun n f hf => ?_⟩
    obtain ⟨k,hk,hb⟩ := H n (encode f)
    rw [walsh_eq_spectrum hf,← spectrum_eq hf]
    exact (Nat.cast_le.mpr (parity_optimal.mp hk)).trans hb
  · intro h ε hε
    obtain ⟨C,hC,H⟩ := h ε hε
    refine ⟨C,hC,fun n f => ⟨_,parity_at_min f,?_⟩⟩
    simpa only [PDT,encode_sign,walsh_count] using H n _ (is_sign f)

theorem abelian_iff : AbelianSubpower ↔ Abelian := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,H⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro G _ _ f hf
    obtain ⟨k,hk,hb,_,_⟩ := H G (encode f)
    rw [spectrum_eq hf] at hb
    have hcost : (CDT f : ℝ) ≤ C * (spectrum f : ℝ)^ε :=
      (Nat.cast_le.mpr (char_optimal.mp hk)).trans hb
    refine ⟨hcost,comm_le f,(Nat.cast_le.mpr (comm_le f)).trans ?_⟩
    rw [literal_rank hf,Nat.cast_mul,Nat.cast_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left hcost (by norm_num)
  · intro h ε hε
    obtain ⟨C,hC,H⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro G _ _ f
    have hcost : (charCost f : ℝ) ≤ C * (sparsity f : ℝ)^ε := by
      have h' := (H G _ (is_sign f)).1
      rw [CDT,encode_sign] at h'
      exact h'
    refine ⟨_,char_at_min f,hcost,(char_at_min f).protocol,?_⟩
    rw [rank_identity,Nat.cast_mul,Nat.cast_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left hcost (by norm_num)

theorem lift_iff : XorLifting ↔ Lift := by
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun n f hf => ?_⟩
    obtain ⟨k,hk,hb⟩ := H n (encode f) (comm f) (PaperAudit.optimal.mpr le_rfl)
    rw [walsh_eq_spectrum hf,← spectrum_eq hf]
    exact (Nat.cast_le.mpr (parity_optimal.mp hk)).trans hb
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun n f k hp => ⟨_,parity_at_min f,?_⟩⟩
    have ht := H n _ (is_sign f)
    rw [PDT,comm,encode_sign,walsh_count] at ht
    refine ht.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr (PaperAudit.optimal.mp hp)) _) hC.le) (by positivity)

end LogRank.QueryAudit
