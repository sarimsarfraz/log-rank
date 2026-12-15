module

public import LogRank.TangentRun.Complete
public import LogRank.Alphabet.Parity
public import LogRank.Alphabet.Recode

@[expose] public section
noncomputable section

/- Release 1 corollary. The rank is that of the original real matrix.
   The first two proofs generalize ScaleBridge/Heavy.lean to arbitrary leaf labels. -/
namespace LogRank
open Finset Matrix Real
open scoped Classical

namespace ValueProtocol
variable {X Y Z : Type} {f : X → Y → Z} {d : ℕ}

/-- Follow a heavier child without assuming the two inputs are independent. -/
theorem heavy (h : ValueProtocol f d) (μ : X × Y → ℝ) (hm : ∀ z, 0 ≤ μ z)
    (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ W ⊆ T, ∃ b : Z, (∀ x ∈ U, ∀ y ∈ W, f x y = b) ∧
      (∑ z ∈ S ×ˢ T, μ z) ≤ (∑ z ∈ U ×ˢ W, μ z) * 2^d := by
  induction h generalizing S T with
  | leaf b n =>
    exact ⟨S,Subset.rfl,T,Subset.rfl,b,fun _ _ _ _ => rfl,
      le_mul_of_one_le_right (sum_nonneg fun i _ => hm i) (one_le_pow₀ (by norm_num))⟩
  | alice q F n _ ih =>
    obtain ⟨a,ha⟩ := Protocol.heavier μ (S ×ˢ T) fun z => q z.1
    have e : (S ×ˢ T).filter (fun z => q z.1 = a) =
        (S.filter (fun x => q x = a)) ×ˢ T := by ext; simp; tauto
    rw [e] at ha
    obtain ⟨U,hu,W,hw,b,hf,hc⟩ := ih a (S.filter (fun x => q x = a)) T
    refine ⟨U,hu.trans (filter_subset _ _),W,hw,b,?_,?_⟩
    · intro x hx y hy
      change F (q x) x y = b
      rw [(mem_filter.mp (hu hx)).2]
      exact hf x hx y hy
    · rw [pow_succ,← mul_assoc]
      exact ha.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  | bob q F n _ ih =>
    obtain ⟨a,ha⟩ := Protocol.heavier μ (S ×ˢ T) fun z => q z.2
    have e : (S ×ˢ T).filter (fun z => q z.2 = a) =
        S ×ˢ (T.filter (fun y => q y = a)) := by ext; simp [and_assoc]
    rw [e] at ha
    obtain ⟨U,hu,W,hw,b,hf,hc⟩ := ih a S (T.filter (fun y => q y = a))
    refine ⟨U,hu,W,hw.trans (filter_subset _ _),b,?_,?_⟩
    · intro x hx y hy
      change F (q y) x y = b
      rw [(mem_filter.mp (hw hy)).2]
      exact hf x hx y hy
    · rw [pow_succ,← mul_assoc]
      exact ha.trans (mul_le_mul_of_nonneg_right hc (by norm_num))

theorem joint [Fintype X] [Fintype Y] {B : ℝ} (h : ValueProtocol f d) (hd : (d:ℝ) ≤ B) :
    (∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → (∑ z, μ z) = 1 →
      ∃ (S : Finset X) (T : Finset Y) (b : Z), (∀ x ∈ S, ∀ y ∈ T, f x y = b) ∧
        (2:ℝ)^(-B) ≤ ∑ z ∈ S ×ˢ T, μ z) := by
  intro μ hm hμ
  obtain ⟨S,_,T,_,b,hf,hc⟩ := h.heavy μ hm univ univ
  rw [univ_product_univ,hμ] at hc
  refine ⟨S,T,b,hf,(rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg hd)).trans ?_⟩
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,← one_div,div_le_iff₀ (by positivity)]
  exact hc

end ValueProtocol

private lemma increasing_rate {C c : ℝ} (hC : 0 < C) (hc : c < 1)
    {r s : ℕ} (h : r ≤ s) : tangentRate C c r ≤ tangentRate C c s := by
  unfold tangentRate
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]))
    (log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr h) _))
    (sub_nonneg.mpr hc.le)) hC.le

/-- The finite-alphabet loss depends on k, uniformly in the real encoding. -/
theorem tangent_finite_outputs :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
      (g : Z → ℝ), Function.Injective g → ∀ f : X → Y → Z,
      let k := Fintype.card Z
      let r := (Matrix.of fun x y => g (f x y)).rank
      let B := (Nat.clog 2 k : ℝ) * tangentRate C c (((r + 1)^(k-1) : ℕ) : ℝ)
      (∃ n : ℕ, ValueProtocol f n ∧ (n:ℝ) ≤ B) ∧
      (∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → (∑ z, μ z) = 1 →
        ∃ (S : Finset X) (T : Finset Y) (b : Z), (∀ x ∈ S, ∀ y ∈ T, f x y = b) ∧
          (2:ℝ)^(-B) ≤ ∑ z ∈ S ×ˢ T, μ z) := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := tangent_bound
  refine ⟨C,c,hC,hc,hc',?_⟩
  intro X Y Z _ _ _ _ g hg f k r B
  let M := Matrix.of fun x y => g (f x y)
  let a := tangentRate C c (((r+1)^(k-1) : ℕ) : ℝ)
  obtain ⟨e,d,hd⟩ := Alphabet.code (univ : Finset Z) (b := k) (by simp [k])
  have bit (i : Fin (Nat.clog 2 k)) : Protocol (fun x y => e (f x y) i) ⌊a⌋₊ := by
    let t := fun z => LogRank.sign (e (Function.invFun g z) i)
    have hr := Alphabet.recode (n := k-1) M (fun _ => t) (fun _ => univ.image g)
      (fun x y => mem_image_of_mem _ (mem_univ (f x y)))
      (fun _ => card_image_le.trans (by rw [card_univ]; dsimp [k]; omega))
    have hb : (Matrix.of fun x y => LogRank.sign (e (f x y) i)).rank ≤ (r+1)^(k-1) := by
      simpa only [M, of_apply, t, Function.leftInverse_invFun hg _, r] using
        hr.trans (Alphabet.choose_le M.rank (k-1))
    obtain ⟨n,hn,hcost⟩ := (h LogRank.sign sign_injective (fun x y => e (f x y) i)).1
    exact hn.mono (Nat.le_floor (hcost.trans (increasing_rate hC hc' hb)))
  have decode (z : Z) : d (e z) = z := hd _ (mem_univ _)
  have hp : ValueProtocol f (Nat.clog 2 k * ⌊a⌋₊) := by
    simpa only [decode] using Alphabet.protocol_bits (fun x y => e (f x y)) d bit
  have hb := Alphabet.round_cost (a := a) (exp_pos _).le (Nat.clog 2 k)
  exact ⟨⟨_,hp,hb⟩,hp.joint hb⟩

#print axioms tangent_finite_outputs
end LogRank
