module
public import LogRank.QueryAudit.Binary
public import LogRank.PaperAudit.Equivalence

/-! Actual minimum costs on literal real sign functions and exact rank. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

def encode {X : Type} (f : X → ℝ) : X → Bool := fun x => decide (f x = 1)

def spectrum (f : G → ℝ) : ℕ :=
  (univ.filter (fun q : AddChar G ℂ =>
    (∑ x, (f x : ℂ) * conj (q x)) / (Fintype.card G : ℂ) ≠ 0)).card

def comm (f : G → ℝ) : ℕ := PaperAudit.D (fun x y => encode f (x+y))

def PDT (f : Cube n → ℝ) : ℕ := parityDepth (encode f)

def CDT (f : G → ℝ) : ℕ := charCost (encode f)

lemma encode_sign {X : Type} (f : X → Bool) : encode (fun x => sign (f x)) = f := by
  funext x
  cases e : f x <;> norm_num [encode,e,sign]

lemma sign_encode {X : Type} {f : X → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) :
    (fun x => sign (encode f x)) = f := by
  funext x
  rcases h x with hx|hx <;> norm_num [encode,sign,hx]

theorem spectrum_eq {f : G → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) :
    sparsity (encode f) = spectrum f := by
  change spectrum (fun x => sign (encode f x)) = _
  rw [sign_encode h]

theorem walsh_eq_spectrum {f : Cube n → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) :
    walshCount f = spectrum f := by
  simpa only [sign_encode h,spectrum_eq h] using walsh_count (encode f)

theorem literal_rank {f : G → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) :
    (Matrix.of fun x y => f (x+y)).rank = spectrum f := by
  rw [← spectrum_eq h,← rank_identity]
  unfold additionMatrix
  have he (z : G) := congrFun (sign_encode h) z
  simp only [he]

theorem comm_le (f : G → ℝ) : comm f ≤ 2 * CDT f :=
  PaperAudit.optimal.mp (char_at_min (encode f)).protocol

theorem binary_costs (f : Cube n → ℝ) : CDT f = PDT f := same_depth _

theorem comm_iff {f : G → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) (k : ℕ) :
    comm f ≤ k ↔ ∃ t : PaperAudit.Tree G G, (∀ x y, sign (t.run x y) = f (x+y)) ∧
      ∀ x y, t.cost x y ≤ k := by
  rw [comm,PaperAudit.optimal_semantics]
  constructor
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,fun x y => by rw [ht]; exact congrFun (sign_encode h) _,hc⟩
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,funext fun x => funext fun y =>
      sign_injective ((ht x y).trans (congrFun (sign_encode h) _).symm),hc⟩

theorem PDT_iff {f : Cube n → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) (k : ℕ) :
    PDT f ≤ k ↔ ∃ t : MaskTree n, (∀ x, sign (t.run readMask x) = f x) ∧
      ∀ x, t.bits readMask (fun _ => 1) x ≤ k := by
  rw [PDT,← parity_optimal,parity_iff]
  constructor
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,fun x => by rw [ht]; exact congrFun (sign_encode h) _,hc⟩
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,funext fun x =>
      sign_injective ((ht x).trans (congrFun (sign_encode h) _).symm),hc⟩

theorem CDT_iff {f : G → ℝ} (h : ∀ x, f x = -1 ∨ f x = 1) (k : ℕ) :
    CDT f ≤ k ↔ ∃ t : CharTree G, (∀ x, sign (t.run observe x) = f x) ∧
      ∀ x, t.bits observe price x ≤ k := by
  rw [CDT,← char_optimal,character_iff]
  constructor
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,fun x => by rw [ht]; exact congrFun (sign_encode h) _,hc⟩
  · rintro ⟨t,ht,hc⟩
    exact ⟨t,funext fun x =>
      sign_injective ((ht x).trans (congrFun (sign_encode h) _).symm),hc⟩

end LogRank.QueryAudit
