module

public import LogRank.ScaleTransfer.Dilution

/-!
# Grouping every atom and inserting the unused signal positions

Full groups are read first. The remaining tests, including all
perpendicular placements, are ordinary Euclidean readouts. This keeps
the estimate valid on an arbitrary vector in both input spaces.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G X : Type} [Fintype H] [Fintype G] {N b k m g s : ℕ}
  {L : Gauge (Fin b → H)} {p : H → ℝ} {F M : ℝ} {S : Set (H → ℂ)}

structure Side (L : Gauge (Fin b → H)) (p : H → ℝ) (F M : ℝ)
    (S : Set (H → ℂ)) (g : ℕ) : Prop where
  step : 0 < b
  unit : vnorm p = 1
  radius : 2 ≤ M
  factor : F ≤ M
  group : F^2 ≤ (g+1:ℝ)
  bound : LocalBound L S M
  phases : HasPhases S

def spare (p : H → ℝ) (n : ℕ) (v : H → ℂ) := (v ⬝ᵥ lift p)^n

lemma Side.size (h : Side L p F M S g) :
    ∀ d ∈ localSet p F S, cnorm d ≤ M :=
  h.bound.size (by linarith only [h.radius]) h.factor p

lemma Side.signal (h : Side L p F M S g) (s k : ℕ) :
    Reads (filtered L (s+k)) (pw k) (spare p s) 1 :=
  (signal_group L h.unit s).read k

lemma Side.group_all (h : Side L p F M S g) (hs : m*g ≤ s)
    {d : Fin N → H → ℂ} (hd : ∀ i, d i ∈ localSet p F S)
    {r : Fin N → ℕ} (hr : ∑ i, r i = m) :
    ReadGroup L (s+m) (fun v => spare p s v * ∏ i, (v ⬝ᵥ d i)^(r i)) (M^(b*N)) := by
  have hm : 1 ≤ M := by linarith only [h.radius]
  have hh := ReadGroup.prod univ
    (fun i _ => h.bound.group h.step h.unit hm h.group (hd i) (r i))
  rw [← sum_mul,hr,prod_const,card_univ,Fintype.card_fin,← pow_mul] at hh
  have hj := hh.mul (signal_group L h.unit (s-m*g))
  rw [mul_one,show m*(g+1)+(s-m*g) = s+m by rw [Nat.mul_add,Nat.mul_one]; omega] at hj
  refine hj.congr fun v => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← sum_mul,hr,mul_assoc,← pow_add,
    Nat.add_sub_of_le hs,mul_comm]
  rfl

lemma Side.read (h : Side L p F M S g) (hs : k*g ≤ s) (hk : m ≤ k)
    {d : Fin N → H → ℂ} (hd : ∀ i, d i ∈ localSet p F S)
    {r : Fin N → ℕ} (hr : ∑ i, r i = m) :
    Reads (filtered L (s+k)) (pw (k-m))
      (fun v => spare p s v * ∏ i, (v ⬝ᵥ d i)^(r i)) (M^(b*N)) := by
  have hh := (h.group_all ((Nat.mul_le_mul_right g hk).trans hs) hd hr).read (k-m)
  rwa [show s+m+(k-m) = s+k by omega] at hh

variable {K : Gauge (Fin b → G)} {q : G → ℝ} {F' : ℝ} {T : Set (G → ℂ)} {g' t : ℕ}
  {v : X → H → ℂ} {w : X → G → ℂ}

def twoFilters (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (v : X → H → ℂ) (w : X → G → ℂ) (s t : ℕ) :=
  fun i => pair (filtered L s (v i)) (filtered K t (w i))

def padding (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ)
    (s t : ℕ) :=
  fun i => spare p s (v i) * spare q t (w i)

lemma padded_signal (h : Side L p F M S g) (h' : Side K q F' M T g') (s t k : ℕ) :
    Reads (twoFilters L K v w (s+k) (t+k)) (fun i => pw k (pair (v i) (w i)))
      (padding p q v w s t) 1 := by
  have hr := ((h.signal s k).pre v).tensor zero_le_one ((h'.signal t k).pre w) zero_le_one
  rw [one_mul] at hr
  exact hr.comp_one zero_le_one (Reads.paired _ _ _)

lemma padded_moment (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (N : ℕ) :
    Moment (twoFilters L K v w (s+k) (t+k)) (fun i => pair (v i) (w i))
      (padding p q v w s t) (pairSet (localSet p F S) (localSet q F' T)) N k
      ((M^(b*N))^2) := by
  intro d hd m hm r hr
  have he : ∀ i, ∃ u ∈ localSet p F S, ∃ y ∈ localSet q F' T, pair u y = d i := hd
  choose u hu y hy heq using he
  have hM : 0 ≤ M := by linarith only [h.radius]
  have hh := ((h.read hs hm hu hr).pre v).tensor (by positivity)
    ((h'.read ht hm hy hr).pre w) (by positivity)
  rw [← sq] at hh
  have hj := hh.comp_one (sq_nonneg _) (Reads.paired _ _ _)
  refine (hj.mono (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num)))).congr ?_
  intro i
  simp only [padding,← heq,dot_pair,mul_pow,prod_mul_distrib]
  ring

end LogRank.ScaleTransfer.Coord
