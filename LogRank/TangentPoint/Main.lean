module
public import LogRank.TangentPoint.Spec
public import LogRank.TangentQuantum.Rms
public import LogRank.TangentBudget.Markov

/-!
# Simultaneous pointwise bounds for a trial
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentPoint
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower TangentBudget
open TangentCoarse (rate Trial gain)
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U V I : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype I]
  {E : I → Type} [∀ i, Fintype (E i)]
  {p : Plan} {K C₀ C a : ℝ} {D L₀ L B H J m : ℕ}
  {ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}

/-- Normalizing a field by its target pointwise threshold turns a relative
mean square estimate into a test for the common exceptional set. -/
private lemma scale_bad {d e t : ℝ} {v : X → Y → ℝ} (hd : 0 < d) (ht : 0 < t)
    (hv : rms η v ≤ e*t) :
    η.E (fun x => (vnorm (v x)/(d*t))^2) ≤ (e/d)^2 := by
  calc
    _ = (rms η v / (d*t))^2 := by
      simp only [div_eq_inv_mul,mul_pow,Law.E_mul_left,rms_sq]
    _ ≤ (e*t / (d*t))^2 := pow_le_pow_left₀ (div_nonneg (rms_nn _ _) (by positivity))
      (div_le_div_of_nonneg_right hv (by positivity)) _
    _ = _ := by rw [mul_div_mul_right _ _ ht.ne']

private lemma card_bound (q : Checks p K C₀ C D L₀ L B H J)
    (hI : (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1)) :
    (Fintype.card (Option I):ℝ) ≤ 10^8*(p.D₀+1)^2 ∧
    (Fintype.card (Bool × Option I):ℝ) ≤ 10^4*((p.n:ℝ)+1) := by
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ (show 1 ≤ p.D₀+1 by
        linarith only [q.D₀_ge]) (by decide)) (by norm_num))
    rw [q.D₀_eq]
    rw [q.n_eq] at hI
    push_cast at hI
    linarith only [hI,Nat.cast_nonneg (α := ℝ) D]
  · linarith only [hI,Nat.cast_nonneg (α := ℝ) p.n]

private lemma rank_bound (hk : 2 ≤ K)
    (hu : K^rate ≤ (Fintype.card U:ℝ)) {r : ℝ} (hr : (p.N:ℝ)*p.T*r ≤ K^(rate/2))
    {A : Type} [Fintype A] (ha : (Fintype.card A:ℝ) ≤ r * Fintype.card Y / Fintype.card U) :
    (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card Y) := by
  have hk' : 0 < K := by linarith
  have hu' : 0 < (Fintype.card U:ℝ) := (rpow_pos_of_pos hk' _).trans_le hu
  calc
    _ ≤ (p.N:ℝ)*p.T*(r * Fintype.card Y / Fintype.card U) := by gcongr
    _ = ((p.N:ℝ)*p.T*r) * Fintype.card Y / Fintype.card U := by ring
    _ ≤ K^(rate/2) * (Fintype.card Y : ℝ) / K^rate := by gcongr
    _ = _ := by rw [rpow_neg hk'.le,div_eq_inv_mul]

private lemma dim_bound (q : Checks p K C₀ C D L₀ L B H J) (hk : 2 ≤ K)
    (hy : (Fintype.card Y:ℝ) ≤ K^p.D₀) : (Fintype.card Y:ℝ) ≤ K^(5*p.D₀) :=
  hy.trans (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.D₀_ge]))

private lemma action_bound (q : Checks p K C₀ C D L₀ L B H J)
    {W : Matrix (X × U) X ℝ} {e : ℝ} (he : e ≤ p.ε) (hy : Bdd η y 1)
    (h : rms η (action W y) ≤ growth C (5*p.D₀) rate * rms η y + e) :
    rms η (action W y) ≤ 3*p.G₀/2 := by
  rw [← q.growth] at h
  linarith only [h,he,q.ε_le,q.w_le,q.G₀_ge,
    mul_le_mul_of_nonneg_left (rms_le zero_le_one hy) q.G₀_pos.le]


/-- Obtain the Markov estimates before applying any conditioning. -/
private lemma estimates (q : Checks p K C₀ C D L₀ L B H J) (hk : 2 ≤ K)
    (hm : p.possible B m) (hu : K^rate ≤ (Fintype.card U:ℝ))
    (ht : Trial ν y Z K p.D₀ p.δ p.σ a C m L B H) (hρ : Change ν ρ (K^(a-17*p.σ)))
    (hY : (Fintype.card Y:ℝ) ≤ K^p.D₀) (hy : Bdd ρ y 1)
    (f : ∀ i, X → E i → ℝ) (g : X → V → ℝ)
    (hI : (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1))
    (hE : ∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀) (hf : ∀ i, Bdd ρ (f i) 1)
    (hV : (Fintype.card V:ℝ) ≤ K^p.D₀) (hg : Bdd ρ g 1) :
    ∃ (η : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ η (K^(2*rate)) ∧ (∀ x i t, ρ t = 0 → W (x,i) t = 0) ∧
      gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) ∧
      rms η (action W y) ≤ 3*p.G₀/2 ∧ Growth p η W y ∧
      rms η (leibniz W g g) ≤ (10^5*(2+p.D₀)^(2*B)*p.G₀)*(m:ℝ)^(-0.225:ℝ) ∧
      ∀ i, rms η (action W (f i)) ≤ 3*p.G₀/2 ∧
        ∃ (A : Type) (_ : Fintype A) (M : Matrix (U × E i) A ℝ),
          (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card (E i)) ∧
          Mᵀ * M = 1 ∧
          rms η (fun x => action W (f i) x - M *ᵥ (Mᵀ *ᵥ action W (f i) x)) ≤ p.ε := by
  let R : Option I → Type := Option.rec (motive := fun _ => Type) V E
  let ι : ∀ j : Option I, Fintype (R j) := Option.rec (motive := fun j => Fintype (R j))
    (inferInstanceAs (Fintype V)) (fun i => inferInstanceAs (Fintype (E i)))
  let r : ∀ j, X → R j → ℝ := Option.rec (motive := fun j => X → R j → ℝ) g f
  have hR : ∀ j : Option I, (@Fintype.card (R j) (ι j):ℝ) ≤ K^p.D₀ := by
    rintro (_|i)
    · exact hV
    · exact hE i
  have hr : ∀ j : Option I, @Bdd X (R j) _ (ι j) ρ (r j) 1 := by
    rintro (_|i)
    · exact hg
    · exact hf i
  obtain ⟨η,P,hP,v,u,W,b,T,e,hη,hb,hb',_,_,he,he',hw,hny,hn,hgap⟩ :=
    @ht ρ hρ (Option I) _ R ι r p.ε (card_bound q hI).1 hR hr q.ε_pos q.ε_one (q.trial m hm)
  have hs : Shift ρ η (K^(2*rate)) := hη
  have hsupp : ∀ x i t, ρ t = 0 → W (x,i) t = 0 := by
    intro x i t ht
    apply hw.support
    exact le_antisymm ((hs t).trans_eq (by rw [ht,mul_zero])) (η.nn t)
  have hy' := hy.shift hs
  have hg' := hg.shift hs
  refine ⟨η,W,hη,hsupp,hgap, action_bound q he' hy' (hw.relative y (dim_bound q hk hY)
    hy' hny),?_,?_,?_⟩
  · intro M hM
    have hbM : Bdd η (fun t => M *ᵥ y t) 1 := fun x hx =>
      (vnorm_small hM _).trans (hy' x hx)
    obtain ⟨N,hN,hfy⟩ := hny
    have hnM : Named η u.v (fun t => M *ᵥ y t) b :=
      ⟨M * N,(Op.of_small hM).on_left hN,fun x hx => by simp only [hfy x hx,mulVec_mulVec]⟩
    have hd := hw.relative _ (dim_bound q hk hY) hbM hnM
    rw [← q.growth] at hd
    exact hd.trans (add_le_add_right he' _)
  · refine (hw.product g g hg' (hn none) hg' (hn none)).trans ?_
    rw [error,← q.growth,mul_comm 2 B,pow_mul]
    have hD := q.D₀_ge
    have hG := q.G₀_ge
    have hd : 1 ≤ (2+p.D₀)^B := one_le_pow₀ (by linarith)
    have hL : 1 ≤ ((2+p.D₀)^B)^2 * p.G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hG
    have hM : p.G₀ * b^2 ≤ ((2+p.D₀)^B)^2 * p.G₀ := by rw [mul_comm]; gcongr
    have ht' : 0 ≤ (m:ℝ)^(-0.225:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hM ht',he'.trans (q.precision m hm).1,
      mul_le_mul_of_nonneg_right hL ht',ht']
  intro i
  have hf' := (hf i).shift hs
  have hdim := dim_bound q hk (hE i)
  refine ⟨action_bound q he' hf' (hw.relative _ hdim hf' (hn (some i))),?_⟩
  obtain ⟨A,hA,M,hc,horth,hrms⟩ := hw.compress _ hdim hf' (hn (some i))
  exact ⟨A,hA,M,rank_bound hk hu (q.rank m hm e he he') hc,horth,hrms.trans he'⟩


/-- All fields and compression spaces are named before conditioning. The two
tests at the extra index control the pairing input and the product defect. -/
theorem pointwise : Pointwise := by
  intro X Y U V I _ _ _ _ _ E _ p K C₀ C a D L₀ L B H J m ν ρ y Z
    q hk hm hu ht hρ hY hy f g z hI hE hf hV hg hz
  obtain ⟨η,W,hη,hw,hgap,hy',hrel,hg',hall⟩ :=
    estimates q hk hm hu ht hρ hY hy f g hI hE hf hV hg
  obtain ⟨hz,hz2⟩ := hz η W hη hw hgap hy' hrel
  choose A ι M hc horth hrms using fun i => (hall i).2
  let F (i : I) := action W (f i)
  let R (i : I) (x : X) := F i x - M i *ᵥ ((M i)ᵀ *ᵥ F i x)
  let d := (m:ℝ)^(-0.225:ℝ)
  let e := 10^5*(2+p.D₀)^(2*B)*p.G₀
  let bad (j : Bool × Option I) (x : X) : ℝ :=
    match j with
    | (false,none) => vnorm (action W y x) / (p.G * (1/2))
    | (true,none) => vnorm (leibniz W g g x) / (p.G * d)
    | (false,some i) => vnorm (F i x) / (p.G * 1)
    | (true,some i) => vnorm (R i x) / (p.G * p.ε)
  have hG := q.G_pos
  have he := q.ε_pos
  have hd : 0 < d := he.trans_le (q.precision m hm).1
  have he' : 3*p.G₀ ≤ e := by
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 10^5).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith only [q.D₀_ge]))))
        q.G₀_pos.le
  have hb : ∀ j, η.E (fun x => (bad j x)^2) ≤ (e/p.G)^2 := by
    rintro ⟨(_|_),(_|i)⟩
    · exact scale_bad (v := action W y) hG (by norm_num : (0:ℝ) < 1/2)
        (by linarith only [hy',he'])
    · exact scale_bad (v := F i) hG zero_lt_one (by
        unfold F
        linarith only [(hall i).1,he',q.G₀_ge])
    · exact scale_bad (v := leibniz W g g) hG hd hg'
    · exact scale_bad (v := R i) hG he ((hrms i).trans
        (le_mul_of_one_le_left he.le (by linarith only [he',q.G₀_ge])))
  obtain ⟨τ,hτ,hkeep⟩ := q.keep (z W) bad (card_bound q hI).2 hz hz2 hb
  refine ⟨τ,W,Shift.trans hη hτ,hw,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hkeep x hx
    exact ⟨h1,by simpa only [mul_one_div] using
        (div_le_one (by positivity : 0 < p.G * (1/2))).mp (h2 (false,none)),
      (div_le_one (mul_pos hG hd)).mp (h2 (true,none))⟩
  · intro i
    refine ⟨A i,ι i,M i,hc i,horth i,?_⟩
    intro x hx
    have h := (hkeep x hx).2
    exact ⟨by simpa only [mul_one] using
        (div_le_one (by positivity : 0 < p.G * 1)).mp (h (false,some i)),
      (div_le_one (mul_pos hG he)).mp (h (true,some i))⟩

end LogRank.TangentPoint

