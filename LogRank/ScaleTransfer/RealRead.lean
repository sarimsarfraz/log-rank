module

public import LogRank.ScaleTransfer.ReadData

/-! Real form of the readout inequality on a linear combination of signal pairs. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J X U : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J] [Fintype X]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {p : H → ℝ} {q : G → ℝ} {F M R : ℝ}
  {b ℓ g g' s t : ℕ} {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

def combine (c : X → ℝ) (f : X → U → ℝ) := ∑ i, c i • f i

omit [Fintype H] in
lemma combine_apply [Fintype U] (B : Matrix H U ℝ) (c : X → ℝ) (f : X → U → ℝ) :
    B *ᵥ combine c f = combine c (fun i => B *ᵥ f i) := by
  simp only [combine,mulVec_sum,mulVec_smul]

lemma lift_combine (c : X → ℝ) (f : X → U → ℝ) :
    lift (combine c f) = mix (lift c) (fun i => lift (f i)) := by
  funext a
  simp only [combine,lift,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]

def powerPair (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (powR s p) (powR t q)

def filteredR (L : Gauge (Fin b → H)) (n : ℕ) (p : H → ℝ) :=
  blockRoot L n *ᵥ powR n p

def filteredPair (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (filteredR L s p) (filteredR K t q)

def observable (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i))
    (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (measured C O p q) (filteredPair L K s t p q)

lemma filteredR_lift (L : Gauge (Fin b → H)) (k : ℕ) (p : H → ℝ) :
    lift (filteredR L k p) = filtered L k (lift p) := by
  rw [filteredR,← opC_lift,lift_pow]
  rfl

omit [Fintype X] in
lemma lift_filteredPair (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ) :
    (fun i => lift (filteredPair L K s t (v i) (w i))) =
      twoFilters L K (fun i => lift (v i)) (fun i => lift (w i)) s t := by
  funext i
  rw [filteredPair,lift_pair,filteredR_lift,filteredR_lift]
  rfl

omit [Fintype X] in
lemma lift_observable (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i))
    (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ) :
    (fun i => lift (observable L K C O s t (v i) (w i))) =
      tested L K (fun i => lift (measured C O (v i) (w i)))
        (fun i => lift (v i)) (fun i => lift (w i)) s t := by
  funext i
  rw [observable,lift_pair]
  exact congrArg (pair _) (congrFun (lift_filteredPair L K s t v w) i)

lemma lift_padding (c : X → ℝ) (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ)
    (p : H → ℝ) (q : G → ℝ) :
    ‖∑ i, lift c i * padding p q (fun i => lift (v i)) (fun i => lift (w i)) s t i‖ =
      |powerPair s t p q ⬝ᵥ combine c (fun i => powerPair s t (v i) (w i))| := by
  rw [dotProduct_comm,← Real.norm_eq_abs,← Complex.norm_real,← dot_lift,lift_combine,mix_dot]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [padding,spare,powerPair,lift_pair,lift_pow,dot_pair,dot_pw]

theorem Scored.real_read (a : Scored N A Y C F Q p q)
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (v : X → H → ℝ) (w : X → G → ℝ) (c : X → ℝ)
    (hw : ∀ i, c i ≠ 0 → w i ∈ Q) :
    |powerPair (s+2*ℓ) (t+2*ℓ) p q ⬝ᵥ
      combine c (fun i => powerPair (s+2*ℓ) (t+2*ℓ) (v i) (w i))| ≤
    vnorm (combine c (fun i => filteredPair (firstList A V F) (observations Y b)
      (s+2*ℓ) (t+2*ℓ) (v i) (w i))) / 16 +
    100^ℓ * vnorm (combine c (fun i => observable (firstList A V F) (observations Y b)
      C O (s+ℓ) (t+ℓ) (v i) (w i))) := by
  obtain ⟨z,hz,u,hu,he⟩ := a.insert h hm hv ho
  rw [← lift_padding,← cnorm_lift,← cnorm_lift,lift_combine,lift_combine,
    lift_filteredPair,lift_observable]
  refine division hz ⟨u,hu,?_⟩
  intro i hi
  exact he _ _ (hw i (by intro h0; apply hi; simp only [lift,h0,Complex.ofReal_zero]))

end LogRank.ScaleTransfer.Coord
