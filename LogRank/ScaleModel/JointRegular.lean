module
public import LogRank.ScaleModel.Twin
public import LogRank.ScaleInput.Main

/-! The mixed tests for every choice of primitive outputs follow from the one common source. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

open Channel
namespace Scenario

variable {z : X → C.H → ℝ} {a : X → U → ℝ}
  {L : Matrix (J → Z) (U × C.H) ℝ} {f : J → TwinField X Z}
  {A : J → Channel Z b.p} {u : ∀ j, X → (A j).U → ℝ}
  {g : ∀ j, X → (A j).J → ℝ} {w : ∀ j, X → (A j).H → ℝ}

structure Pencil [DecidableEq J] (D : Scenario T C) (μ : Law X) (G : ℝ) (a : X → U → ℝ)
    (L : Matrix (J → Z) (U × C.H) ℝ) : Prop where
  dimension : (Fintype.card U:ℝ) ≤ b.s.K^b.s.D
  op : Op L (b.largeBase G ^ 2)
  unit : Bdd μ a 1
  cap : ∀ x, 0 < μ x → Op (slice L (a x)) b.inputCap
  read : ∃ n d : ℕ, Readable μ D.pack (b.largeBase G) n d a ∧ n ≤ b.length ∧ d ≤ b.m*(b.p+2)

namespace Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
  (ho : ∀ j, D.Realizes μ G (f j) (A j) (u j) (g j) (w j))

include ho in
omit [Fintype J] in
lemma slot_reads (i : Index J b.p) :
    D.Reads μ G (fun x => actualSlots A (fun j => u j x) (fun j => g j x) i) := by
  rcases i with ⟨j,(_|_)⟩
  · exact (ho j).last
  · exact (ho j).low

lemma slot_degree (hm : Fintype.card J ≤ b.m) (j : J) :
    Fintype.card (Rest j)*1 + Fintype.card (Index J b.p)*1 ≤ b.m*(b.p+2) := by
  simp only [Index,Fintype.card_sigma,Fintype.card_option,Fintype.card_fin,sum_const,
    card_univ,smul_eq_mul,mul_one]
  have hj : Fintype.card (Rest j) ≤ Fintype.card J := Fintype.card_subtype_le _
  have hh := Nat.mul_le_mul_right (b.p+1) hm
  rw [Nat.mul_succ b.m (b.p+1)]
  omega

include h q ho

lemma output_regular (hi : ∃ n d : ℕ, Readable μ D.pack (b.largeBase G) n d a ∧ n ≤ b.length ∧ d ≤ b.m*(b.p+2))
    (hm : Fintype.card J ≤ b.m) (hz : D.Light μ G z) :
    Regular μ b.s.K b.s.α z a (fun x j => w j x)
      (fun x => actualSlots A (fun j => u j x) (fun j => g j x)) := by
  have he : (fun i j : Index J b.p => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Index J b.p)) := Subsingleton.elim _ _
  unfold Regular
  rw [he]
  intro _
  have h1 : 1 ≤ b.m*(b.p+2) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := q.hm; omega) (by omega))
  have h2 : b.m*(b.p+2) ≤ b.length := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 := h1.trans h2
  obtain ⟨n,d,hr,hn,hd⟩ := hi
  have ht := zero_lt_one.trans_le (q.hl.trans q.ht)
  refine ⟨h.src.scalar q hz.reads h3 h1, h.src.scalar q hr hn hd,
    fun j => h.src.mixed q hz.reads (ho j).high h3 h1 h3 h1,?_,
    b.t⁻¹,by positivity,q.ht',fun j => ?_,hz.spread⟩
  · intro j
    have hw := Readable.product (fun i : Rest j => (ho i.val).high)
    have hs := Readable.product (slot_reads ho)
    have hr' := hw.pair hs
    have ha := slot_degree hm j
    have H := h.src.mixed q hr hr' hn hd (ha.trans h2) ha
    exact H
  · exact (mul_le_mul_of_nonneg_right (ho j).fits.high (by positivity : 0 ≤ b.t⁻¹)).trans q.dimension

lemma bundle_bound [DecidableEq J] (hi : D.Pencil μ G a L) (hm : Fintype.card J ≤ b.m) (hz : D.Light μ G z) :
    |difference μ L z a A (fun x j => u j x) (fun x j => g j x) (fun x j => w j x)| ≤ τ :=
  q.difference_bound hm (fun j => (ho j).fits) hi.dimension h.valid.input h.valid.output
    hi.op hi.unit hz.unit (fun x hx j => (ho j).uBound x hx)
    (fun x hx j => (ho j).gBound x hx) (fun x hx j => (ho j).wBound x hx)
    (fun x hx j => (ho j).caps x hx) (fun x hx j => (ho j).op x hx)
    hi.cap hz.orth (h.output_regular q ho hi.read hm hz)

end Prepared
end Scenario
end LogRank.ScaleModel
