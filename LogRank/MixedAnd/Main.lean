module
public import LogRank.MixedAnd.Recursion

/-!
# Mixed AND evaluation

The first theorem keeps the number of labels and the sum of their
activation ranks separate. Its specialization to a common bound on
label count and ambient ranks is the interface used for products.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling Fractional
open scoped Classical

variable {I X Y A : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

lemma estimates {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    3 * labels d ≤ 2000000 * d^6 ∧
    3 * price d c ≤ 3000000 * d^6 + 6000 * c * d^3 := by
  have h₂ := Nat.pow_le_pow_right hd (by decide : 2 ≤ 6)
  have h₃ := Nat.pow_le_pow_right hd (by decide : 3 ≤ 6)
  have h₄ := Nat.pow_le_pow_right hd (by decide : 4 ≤ 6)
  unfold labels price smoothBits width batchBits t M
  ring_nf
  constructor <;> omega

lemma phases {e W : ℕ} (hw : W < 2^e) : 3^(3*e) * W < 4^(3*e) := by
  refine (Nat.mul_lt_mul_of_pos_left hw (by positivity : 0 < 3^(3*e))).trans_le ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- With 1 plus the label count at most 2^d, and the sum of the ranks
of the nonconstant coefficients on their activation rectangles below
2^e, the cost is O(e (d^6 + c d^3) + c). Only small covered anchors
need public evaluation protocols. -/
theorem mixed_weighted
    (K : Finset A) (T : A → Finset I) (H : A → X → Y → ℝ)
    (P : X → Finset I) (Q : Y → Finset I) (F : Finset I → X → Y → Bool)
    (d e c : ℕ) (hd : 1 ≤ d) (hk : K.card + 1 ≤ 2^d)
    (hr : (∑ a ∈ K with (T a).Nonempty, weight P Q univ univ (T a) (Matrix.of (H a))) < 2^e)
    (hf : ∀ Z x y, Z ⊆ P x → Z ⊆ Q y → sign (F Z x y) =
      ∑ a ∈ K, if T a ⊆ Z then H a x y else 0)
    (hs : ∀ Z, Covered K T Z (2000000 * e * d^6 + 1) → Slice P Q F c Z) :
    Protocol (fun x y => F (P x ∩ Q y) x y)
      (c + 3000000 * e * d^6 + 6000 * e * c * d^3) := by
  let G : Game I X Y A := ⟨K,T,P,Q,F⟩
  obtain ⟨N,hu,hv,hz,hL⟩ := Node.initial (G := G) (fun a => Matrix.of (H a))
    (by intro Z x y hp hq; rw [sum_filter]; exact hf Z x y hp hq)
  obtain ⟨ha,hb⟩ := estimates hd c
  have hcov : N.covered 0 := by rw [Node.covered,hz]; exact .empty
  have hev : G.evaluates c (0 + 3*e * labels d + 1) := by
    intro Z hZ
    apply hs Z (hZ.mono _)
    rw [zero_add]
    apply Nat.add_le_add_right
    convert Nat.mul_le_mul_left e ha using 1 <;> ring
  have hp := N.play hk hd (3*e) hev hcov (phases (hL.trans_lt hr))
  rw [hu,hv] at hp
  obtain ⟨g,hg,he⟩ := hp
  have heq : (fun x y => F (P x ∩ Q y) x y) = g :=
    funext fun x => funext fun y => (he x (mem_univ _) y (mem_univ _)).symm
  rw [heq]
  apply hg.mono
  rw [Nat.add_assoc c]
  apply Nat.add_le_add_left
  convert Nat.mul_le_mul_left e hb using 1 <;> ring

/-- A single public parameter bounds both the number of labels and
the sum of the ambient ranks. Duplicate and constant labels are allowed. -/
theorem mixed : Mixed := by
  intro I X Y A _ _ _ _ K T H P Q F R c hk hr hf hs
  let d := Nat.clog 2 (2 + R)
  have hd : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  have hR : 2 + R ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hw : (∑ a ∈ K with (T a).Nonempty,
      weight P Q univ univ (T a) (Matrix.of (H a))) < 2^d := by
    refine lt_of_le_of_lt ?_ (show R < 2^d by omega)
    refine le_trans ?_ hr
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun a => (T a).Nonempty) K))
    refine sum_le_sum fun a _ => ?_
    rw [← rankOn_univ]
    exact rankOn_mono _ (active_le ..) (active_le ..)
  have h₀ := one_le_pow₀ (n := 8) hd
  have h₁ := Nat.pow_le_pow_right hd (by decide : 7 ≤ 8)
  have h₂ := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hd (by decide : 4 ≤ 8))
  have h₃ := Nat.mul_le_mul_left c h₀
  refine (mixed_weighted K T H P Q F d d c hd (by omega) hw hf ?_).mono ?_
  · exact fun Z hZ => hs Z (hZ.mono (by change _ ≤ 10^20*d^8; ring_nf; omega))
  change _ ≤ 10^30 * (c+1) * d^8
  ring_nf at h₂ h₃ ⊢
  omega

end LogRank.MixedAnd
