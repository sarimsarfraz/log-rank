module
public import LogRank.PPTPacking.Frames
public import LogRank.PPTPacking.Fibers
public import LogRank.Lift.Rectangle
public import LogRank.PPTSites.Average

/-!
# The weighted Walsh frame and its exact fourth moment
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open LogRank.Lift (wal ofReal_wal wal_add_char realCoeff realCoeff_eq char_neg)

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {κ : ℝ}

/-- The coordinate register is the actual Fourier support. -/
def columns (f : G → Bool) (y : G) (s : ↥(support f)) := wal s.val y

def messages (f : G → Bool) (x : G) (s : ↥(support f)) :=
  realCoeff f s.val * wal s.val x

def addTable (f : G → Bool) := fun x y => f (x+y)

def pairSum (f : G → Bool) (p : (↥(support f)) × (↥(support f))) :=
  p.1.val + p.2.val

def multiplicity (f : G → Bool) (g : AddChar G ℂ) :=
  (univ.filter fun p => pairSum f p = g).card

lemma walsh_law (hG : ∀ x : G, x+x=0) (a b : AddChar G ℂ) :
    (equiprobable G).E (fun y => wal a y * wal b y) = if a = b then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [equiprobable_E]
  have he (y : G) : ↑(wal a y * wal b y) = a y * conj (b y) := by
    rw [Complex.ofReal_mul,← ofReal_wal hG a,← ofReal_wal hG b,Complex.conj_ofReal]
  rw [Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [he,char_orthogonal,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_one,apply_ite Complex.ofReal,Complex.ofReal_zero]
  split <;> simp [Fintype.card_ne_zero]

lemma column_frame (hG : ∀ x : G, x+x=0) (f : G → Bool) :
    Isotropic (equiprobable G) (columns f) := by
  intro i j
  unfold columns
  rw [walsh_law hG]
  simp only [Subtype.val_inj]
  split_ifs <;> rfl

lemma represents_add (hG : ∀ x : G, x+x=0) (f : G → Bool) :
    Represents (addTable f) (messages f) (columns f) := by
  intro x y
  apply Complex.ofReal_injective
  rw [addTable,fourier_inversion,← sum_coe_sort (support f)]
  simp only [Complex.ofReal_sum,messages,columns,Complex.ofReal_mul,realCoeff_eq hG,
    ofReal_wal hG,AddChar.map_add_eq_mul,mul_assoc]

lemma cast_bool (P : Prop) [d : Decidable P] :
    Complex.ofReal (if P then 1 else 0) = if P then 1 else 0 := by
  split <;> simp

lemma walsh_fourth (hG : ∀ x : G, x+x=0) (f : G → Bool) (p q) :
    fourth (equiprobable G) (columns f) p q = if pairSum f p = pairSum f q then 1 else 0 := by
  have h := congrArg Complex.ofReal (walsh_law hG (pairSum f p) (pairSum f q))
  simp only [pairSum,wal_add_char hG] at h
  simp only [fourth,Matrix.of_apply,columns,pairSum,h]
  exact cast_bool (pairSum f p = pairSum f q)

lemma zero_sum (hG : ∀ x : G, x+x=0) (f : G → Bool) (p) :
    pairSum f p = 0 ↔ p.1 = p.2 := by
  rw [pairSum,← eq_neg_iff_add_eq_zero,char_neg hG,Subtype.val_inj]

lemma centered_walsh (hG : ∀ x : G, x+x=0) (f : G → Bool) :
    centered (fourth (equiprobable G) (columns f)) = collision (pairSum f) := by
  ext p q
  simp only [centered,Matrix.of_apply,walsh_fourth hG,kr,← zero_sum hG f,collision,
    fiber,mem_filter,mem_univ,true_and]
  by_cases hp : pairSum f p = 0
  · simp [hp,eq_comm]
  simp [hp,eq_comm]

lemma multiplicity_bound (hG : ∀ x : G, x+x=0) (f : G → Bool) (hk : 1 ≤ κ)
    (hb : ∀ g, g ≠ 0 → (multiplicity f g:ℝ) ≤ κ) :
    Op (centered (fourth (equiprobable G) (columns f))) κ := by
  rw [centered_walsh hG]
  exact collision_op (zero_le_one.trans hk) hb

end LogRank.PPT.Packing
