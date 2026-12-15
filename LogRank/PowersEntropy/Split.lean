module
public import LogRank.PowersEntropy.Tests.Groups
public import LogRank.PowersEntropy.Tests.Tails

/-!
# A distinguished register and a shared input on all other registers

Only the first independent draw needs concentration. A partial-trace
condition suffices for the scalar conditional mean bound.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι J : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype J]
  {C c K ε : ℝ} {m : ℕ}

def first (m : ℕ) (i : Fin (m+1)) : Bool := decide (i = 0)

omit [DecidableEq ι] in
lemma first_s (e : Ensemble X ι) (m : ℕ) (x : Bool → X) :
    (e.groups (first m)).s x = firstVec m (e.s (x true)) (e.s (x false)) := by
  unfold firstVec
  change tensorVec (fun i => e.s (x (first m i))) = _
  congr 1
  funext i
  cases i using Fin.cases <;> simp [first]

omit [DecidableEq ι] in
lemma Ensemble.card_pos (e : Ensemble X ι) : 0 < Fintype.card ι := by
  obtain ⟨x,hx⟩ := e.μ.exists_pos
  by_contra! h
  have he := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have := e.unit x hx
  simp [dotProduct] at this

lemma first_mean (e : Ensemble X ι) (F : Mat (Fin (m+1) → ι)) {a : ℝ}
    (hF : Contractive F) (hi : e.Isotropic 4)
    (h : ∀ w : (Fin m → ι) → ℝ, w ⬝ᵥ w = 1 →
      quad (ptr (peeled F)) w ≤ Fintype.card ι * a) (z : X) (hz : 0 < e.μ z) :
    e.μ.E (fun x => quad F (firstVec m (e.s x) (e.s z))) ≤ 4*a := by
  let w := (e.copies (Fin m)).s z
  have hw := (e.copies (Fin m)).unit z hz
  have hp : Contractive (peeled F) := hF.reindex (peel m ι)
  have he : (fun x => quad F (firstVec m (e.s x) (e.s z))) =
      e.test (fixRight (peeled F) w) :=
    funext fun _ => (firstVec_quad _ _ _).trans (fixRight_quad _ _ _).symm
  rw [he]
  refine (hi _ (hp.fixRight hw).1).trans ?_
  rw [fixRight_trace]
  apply (div_le_iff₀ (Nat.cast_pos.mpr e.card_pos : 0 < (Fintype.card ι:ℝ))).mpr
  linarith only [h w hw]

lemma first_tail (e : Ensemble X ι) (F : Mat (Fin (m+1) → ι)) {q : ℝ}
    (hF : Contractive F) (hc : e.Cap C c K) (hε : 0 < ε)
    (hq : ∀ z, 0 < e.μ z → e.μ.E
      (fun x => quad F (firstVec m (e.s x) (e.s z))) ≤ q) :
    (e.μ.samples Bool).prob (fun x => q + ε < (e.groups (first m)).test F x) ≤
      C * exp (-c * K * ε^2) := by
  rw [Law.prob_E,← Law.tensor_const,Law.E_tensor_update (fun _ : Bool => e.μ) true]
  apply Law.E_le_of_forall_le
  intro y hy
  let z := y false
  have hz : 0 < e.μ z := Law.tensor_pos (fun _ : Bool => e.μ) hy false
  let w := (e.copies (Fin m)).s z
  let A := fixRight (peeled F) w
  have hA : Contractive A :=
    (hF.reindex (peel m ι)).fixRight ((e.copies (Fin m)).unit z hz)
  have he (x : X) : quad F (firstVec m (e.s x) (e.s z)) = e.test A x :=
    (firstVec_quad _ _ _).trans (fixRight_quad _ _ _).symm
  have hf : e.μ.E (e.test A) ≤ q := by
    simpa only [he] using hq z hz
  have hg (x : X) : (e.groups (first m)).test F (Function.update y true x) = e.test A x := by
    rw [Ensemble.test,first_s,Function.update_self,Function.update_of_ne (by decide)]
    exact he _
  refine le_trans ?_ (hc A hA ε hε)
  rw [Law.prob_E]
  refine e.μ.E_mono fun x _ => ?_
  rw [hg]
  split
  next h => rw [ite_eq_left (lt_of_le_of_lt (add_le_add hf le_rfl) h)]
  split <;> norm_num

theorem split_comparison : SplitComparison := by
  intro X ι J _ _ _ _ e m N C c K ε M q _ hε _ hc hq hb
  have hq0 (j : J) : 0 ≤ q j := by
    obtain ⟨z,hz⟩ := e.μ.exists_pos
    exact (e.μ.E_nonneg (fun _ => quad_nonneg (M.contractive j).1 _)).trans (hq j z hz)
  have hbad : (e.μ.samples Bool).prob (M.deviation (e.groups (first m)) q ε) ≤ ε^N := by
    rw [mul_assoc] at hb
    refine le_trans (union_estimate _ (fun j x => q j + ε <
      (e.groups (first m)).test (M.F j) x) ?_) hb
    exact fun j => first_tail e (M.F j) (M.contractive j) hc hε (hq j)
  have h := grouped_comparison e (first m) M hε hq0 hbad
  have ht : Fintype.card (Fiber (first m) true) = 1 := by simp [Fiber,first]
  have hf : Fintype.card (Fiber (first m) false) = m := by
    simp [Fiber,first,Fintype.card_subtype]
    rw [show (univ.filter fun i : Fin (m+1) => ¬ i = 0) = univ.erase 0 by ext i; simp]
    simp
  rw [Fintype.sum_bool,ht,hf,one_mul] at h
  exact h

end LogRank.PowersEntropy
