module

public import LogRank.ScaleTransfer.Polynomial

/-!
# The division estimate with inserted signal copies

The same coefficients occur in the test and in the overlap with the
desired signal. A linear relation is required only at the support of
these coefficients.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G X Y : Type} [Fintype H] [Fintype G] [Fintype X] [Fintype Y]
  {b k g g' s t ℓ : ℕ} {L : Gauge (Fin b → H)} {K : Gauge (Fin b → G)}
  {p : H → ℝ} {q : G → ℝ} {F F' M : ℝ} {S : Set (H → ℂ)} {T : Set (G → ℂ)}
  {z : H × G → ℂ} {v : X → H → ℂ} {w : X → G → ℂ} {c : X → ℂ}
  {A : X → Y → ℂ}

def value (v : X → H → ℂ) (w : X → G → ℂ) (z : H × G → ℂ) :=
  fun i => pair (v i) (w i) ⬝ᵥ z

def signalValue (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ) :=
  value v w (pair (lift p) (lift q))

omit [Fintype X] in
lemma padding_add (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ)
    (s t k : ℕ) (i : X) :
    padding p q v w (s+k) (t+k) i =
      padding p q v w s t i * signalValue p q v w i ^ k := by
  simp only [padding,spare,signalValue,value,dot_pair,pow_add,mul_pow]
  ring

structure InsertionData (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (p : H → ℝ) (q : G → ℝ) (F F' M : ℝ) (S : Set (H → ℂ)) (T : Set (G → ℂ))
    (g g' s t ℓ : ℕ) (z : H × G → ℂ) : Prop where
  left : Side L p F M S g
  right : Side K q F' M T g'
  length : 0 < ℓ
  spare_left : 2*ℓ*g ≤ s
  spare_right : 2*ℓ*g' ≤ t
  fit : DivSize M b ℓ
  norm : cnorm ((boost:ℂ) • z) ≤ M^2
  pair_test : PairTest (localSet p F S) (localSet q F' T) ((boost:ℂ) • z)

lemma InsertionData.bound (h : InsertionData L K p q F F' M S T g g' s t ℓ z)
    {r : ℕ} (hk : k ≤ r) (hr : r ≤ 2*ℓ) (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * value v w z i ^ k *
      signalValue p q v w i ^ (r-k)‖ ≤
    2^ℓ * decay^k * cnorm (mix c (twoFilters L K v w (s+r) (t+r))) := by
  have hs : k*g ≤ s+(r-k) := le_trans
    ((Nat.mul_le_mul_right _ (hk.trans hr)).trans h.spare_left) (Nat.le_add_right _ _)
  have ht : k*g' ≤ t+(r-k) := le_trans
    ((Nat.mul_le_mul_right _ (hk.trans hr)).trans h.spare_right) (Nat.le_add_right _ _)
  have hh := insertion (v := v) (w := w) h.left h.right hs ht h.fit h.norm h.pair_test c
  rw [show s+(r-k)+k = s+r by omega,show t+(r-k)+k = t+r by omega] at hh
  refine le_trans (le_of_eq ?_) hh
  apply congrArg (fun x : ℂ => ‖x‖)
  refine sum_congr rfl fun i _ => ?_
  rw [padding_add]
  unfold value
  ring

lemma source_bound {U : Type} [Fintype U] (B : X → U → ℂ) {u : Y → ℂ} {r : ℝ}
    (hu : cnorm u ≤ r) {f : X → ℂ}
    (he : ∀ i, c i ≠ 0 → A i ⬝ᵥ u = f i) :
    cnorm (mix (fun i => c i * f i) B) ≤ r * cnorm (mix c (fun i => pair (A i) (B i))) := by
  have hh : ∀ i, c i * f i = c i * (A i ⬝ᵥ u) := by
    intro i
    by_cases hc : c i = 0
    · simp [hc]
    rw [he i hc]
  rw [funext hh]
  exact ((Reads.consume A B u).mono hu).bound ((cnorm_nn _).trans hu) c

def tested (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (A : X → Y → ℂ) (v : X → H → ℂ) (w : X → G → ℂ) (s t : ℕ) :=
  fun i => pair (A i) (twoFilters L K v w s t i)

theorem division (h : InsertionData L K p q F F' M S T g g' s t ℓ z)
    (hA : ∃ u, cnorm u ≤ 2 * 3^ℓ ∧ ∀ i, c i ≠ 0 →
      A i ⬝ᵥ u = (value v w z i + signalValue p q v w i)^ℓ) :
    ‖∑ i, c i * padding p q v w (s+2*ℓ) (t+2*ℓ) i‖ ≤
      cnorm (mix c (twoFilters L K v w (s+2*ℓ) (t+2*ℓ))) / 16 +
      100^ℓ * cnorm (mix c (tested L K A v w (s+ℓ) (t+ℓ))) := by
  obtain ⟨u,hu,he⟩ := hA
  let U := cnorm (mix c (twoFilters L K v w (s+2*ℓ) (t+2*ℓ)))
  let V := cnorm (mix c (tested L K A v w (s+ℓ) (t+ℓ)))
  let f := fun i => (value v w z i + signalValue p q v w i)^ℓ
  have hV : 0 ≤ V := cnorm_nn _
  have hsrc : cnorm (mix (fun i => c i * f i) (twoFilters L K v w (s+ℓ) (t+ℓ))) ≤
      (2*3^ℓ) * V := source_bound _ hu he
  have hh := divide_power (a := fun i => c i * padding p q v w s t i)
    (P := signalValue p q v w) (D := value v w z)
    (U := U) (V := (2*3^ℓ) * V) h.length (cnorm_nn _) (by positivity)
    (fun _ _ hk => h.bound hk le_rfl c)
  have he' : (∑ i, c i * padding p q v w (s+2*ℓ) (t+2*ℓ) i) =
      ∑ i, c i * padding p q v w s t i * signalValue p q v w i^(2*ℓ) := by
    exact sum_congr rfl fun i _ => by rw [padding_add,mul_assoc]
  rw [he']
  refine le_trans (hh ?_) (add_le_add le_rfl ?_)
  · intro j hj
    have hb := h.bound (v := v) (w := w) hj (by omega) (fun i => c i * f i)
    have hd := decay_pos
    refine le_trans (le_of_eq ?_) (hb.trans (mul_le_mul_of_nonneg_left hsrc (by positivity)))
    apply congrArg (fun x : ℂ => ‖x‖)
    exact sum_congr rfl fun i _ => by unfold f; ring
  change 16^ℓ * (2*3^ℓ * V) ≤ 100^ℓ * V
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hV
  calc
    _ ≤ 16^ℓ * (2^ℓ * (3:ℝ)^ℓ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        ((pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) h.length)) (by positivity))
      (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end LogRank.ScaleTransfer.Coord
