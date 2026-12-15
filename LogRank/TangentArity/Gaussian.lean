module
public import LogRank.TangentArity.Absorb
public import LogRank.TangentArity.Envelope

/-! Moment control from all the partial-contraction estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {M L d n : ℕ} {s : Site Ω}
  {H B ε : ℝ} {f : (A → I) → ℂ}

theorem Smooth.symmetric (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hp : Pure f H)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hev : 2*(Fintype.card A:ℝ)*ε = 1)
    (hM : 16*Fintype.card I / ε^2 ≤ (M:ℝ))
    (hMd : 2*(n*Fintype.card A)^2 ≤ M) (hd : n*Fintype.card A ≤ d)
    (hn : Fintype.card A ≤ n)
    (hr : 4*(radius A B L + 4)^2 ≤ ε^2*(↑(n*Fintype.card A:ℕ):ℝ)) :
    cnorm (sym (repeated f n)) ≤ (1024 * H)^n := by
  let p := draws s I M
  have hc := gaussian_concentrated s he (by linarith only [hu]) h.mesh hM
  obtain ⟨t,ht,hs,ht'⟩ := hc _ (h.good hh hf)
  refine remove_factorial h.slots hn hh.le hev ((lower f h.circ hd h.mesh hMd).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity))
  rw [← E_mul_left]
  refine p.E_mono fun z _ => ?_
  obtain ⟨y,hy,hy'⟩ := hs z
  refine absorb_power h.slots (h.slots.trans_le hn) he hu hev (ht z) hr hh.le
    h.radius_pos.le (norm_nonneg _) ((hy.envelope hp _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg h.radius_pos.le (cnorm_nn _))
      (add_le_add le_rfl hy') _) hh.le

def length (A : Type) [Fintype A] (B : ℝ) : ℕ := ⌈16*Fintype.card A*B^2⌉₊

omit [DecidableEq A] in
lemma length_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) :
    (length A B:ℝ) ≤ 17*Fintype.card A*B^2 := by
  have hm' : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hm
  have hv := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ (n := 2) hb)
  unfold length
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith only [hv]

omit [DecidableEq A] in
lemma radius_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) :
    radius A B (length A B) + 4 ≤ 1100 * (Fintype.card A:ℝ)^4 * B^3 := by
  have hm' : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hm
  have hv := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) hm') (one_le_pow₀ (n := 3) hb)
  unfold radius scale trials
  rw [Nat.cast_mul]
  have hw := mul_le_mul_of_nonneg_left (length_bound hm hb)
    (by positivity : 0 ≤ 64*(Fintype.card A:ℝ)^3 * B)
  linarith only [hw,hv]




lemma radius_condition {m : ℝ} {R : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ B) (hr : 0 ≤ R)
    (hr' : R + 4 ≤ 1100 * m^4 * B^3)
    (hn : (5000*m*B)^10 ≤ (n:ℝ)) :
    4*(R+4)^2 ≤ (1/(2*m))^2*(n*m) := by
  have hp : 0 < m := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  refine le_trans ?_ hn
  calc
    _ = 19360000*m^9*B^6 := by ring
    _ ≤ (5000:ℝ)^10*m^10*B^10 := by gcongr <;> norm_num
    _ = _ := by ring

theorem symmetric_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) (hh : 0 < H)
    (hf : JetBound f H B) (hp : Pure f H)
    (hn : (5000*(Fintype.card A:ℝ)*B)^10 ≤ (n:ℝ)) :
    cnorm (sym (repeated f n)) ≤ (1024 * H)^n := by
  let m := Fintype.card A
  let L := length A B
  let ε := 1/(2*(m:ℝ))
  let d := n*m + 2*trials A L*m
  let M := 1 + 2*(n*m)^2 + ⌈16*Fintype.card I / ε^2⌉₊
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm'' : 0 < (m:ℝ) := by linarith only [hm']
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hs : Smooth A (circle d) M L d B :=
    ⟨circle_orthogonal d,by unfold M; omega,hl,Nat.le_ceil _,Nat.le_add_left _ _,hm,hb⟩
  have he : 2*(m:ℝ)*ε = 1 := by unfold ε; field_simp
  have hu : ε ≤ 1/2 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith only [hm']))
  have hM : 16*Fintype.card I / ε^2 ≤ (M:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have ht : m ≤ n := by
    have hmB : (m:ℝ) ≤ 5000*(m:ℝ)*B := by
      exact (show (m:ℝ) ≤ 5000*m by linarith).trans (le_mul_of_one_le_right (by positivity) hb)
    exact Nat.cast_le.mp (hmB.trans ((le_self_pow₀ (hm'.trans hmB) (by decide : 10 ≠ 0)).trans hn))
  refine hs.symmetric hh hf hp (by unfold ε; positivity) hu he hM
    (by change 2*(n*m)^2 ≤ M; unfold M; omega) (Nat.le_add_right _ _) ht ?_
  rw [Nat.cast_mul]
  exact radius_condition hm' hb hs.radius_pos.le (radius_bound hm hb) hn

end LogRank.TangentArity.Transport

