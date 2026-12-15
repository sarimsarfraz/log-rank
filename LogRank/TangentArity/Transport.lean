module
public import LogRank.TangentArity.TransportCost

/-!
# Dimension-free transport for finite sums of small increments

There are two accumulated offsets. The mean shifts are charged to a
single quadratic budget on all the coefficients. The centered errors
are charged in mean square and cost only a small additional multiple of
the relative entropy, plus an arbitrarily small mesh error.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix

variable {Ω I : Type} [Fintype Ω] [Fintype I]
  {n : ℕ} {R ε τ : ℝ} (s : Site Ω)

theorem induction_bound (P : Law (Fin n → Ω)) (A : Fin n → I → ℂ)
    (F : (I → ℂ) → ℝ) (r a : I → ℂ)
    (hf : Distance F) (he : 0 < ε) (hR : 0 ≤ R)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A r R) :
    P.E (fun z => F (r+a+move A (s.v ∘ z))) -
      (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      √(R+P.KL (s.u.samples (Fin n))) +
        √(cnorm a^2 + ε^2*P.KL (s.u.samples (Fin n)) + n*fee ε τ) := by
  induction n generalizing R r a F with
  | zero =>
    have hv := hd 0
    have hn := s.total_nn P
    simp only [move,univ_eq_empty,sum_empty,add_zero,E_const,Nat.cast_zero,zero_mul] at hv ⊢
    have hh := hf (r+a) 0
    rw [sub_zero] at hh
    exact hh.trans ((cnorm_add r a).trans (add_le_add
      (le_sqrt_of_sq_le (hv.trans (le_add_of_nonneg_right hn)))
      (le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))))
  | succ n ih =>
    obtain ⟨w,hw⟩ := maximal (head P) s.u
    let f (x : Ω) := (rest P x).E (fun z => F (r+a+move A (s.v ∘ Fin.cons x z)))
    let g (y : Ω) := (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ Fin.cons y z)))
    rw [split_mean,s.u.E_samples_succ,← hw.left f,← hw.right g,← E_sub]
    refine le_trans ?_ (add_le_add (charge_drift s P hw hR) (charge_error s P hw a (A 0) he (hA 0)))
    rw [← E_add]
    refine w.E_mono fun z _ => ?_
    let m := meanC (head P) s.v
    let A' (i : Fin n) := A i.succ
    let v := s.v z.2 • A 0
    have hh := ih (rest P z.1) A' (fun t => F (t+v)) (r+m • A 0) (residual s P a (A 0) z)
      (hf.shift v) (add_nonneg hR (sq_nonneg ‖m‖)) (fun i => hA i.succ) (hd.next m)
    refine le_trans (le_of_eq ?_) hh
    refine congrArg₂ (· - ·) ((rest P z.1).E_congr (fun x _ => ?_))
      ((s.u.samples (Fin n)).E_congr (fun y _ => ?_))
    · rw [move_cons]
      unfold residual A' m v
      congr 1
      rw [sub_smul,sub_smul]
      abel
    · rw [move_cons,add_comm]

theorem fin_bound (P : Law (Fin n → Ω)) (A : Fin n → I → ℂ)
    (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : n * fee ε τ ≤ 1) :
    P.E (fun z => F (move A (s.v ∘ z))) -
      (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(P.KL (s.u.samples (Fin n))) + 1 := by
  have hh := induction_bound s P A F 0 0 hf he le_rfl hA hd
  simp only [zero_add,cnorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at hh
  rw [add_mul,one_mul,add_assoc]
  refine hh.trans (add_le_add le_rfl ?_)
  have hk := s.total_nn P
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,sq_sqrt hk]
  linarith only [hn,mul_nonneg (show 0 ≤ 2*ε by positivity) (sqrt_nonneg
    (P.KL (s.u.samples (Fin n))))]

end LogRank.TangentArity.Transport

