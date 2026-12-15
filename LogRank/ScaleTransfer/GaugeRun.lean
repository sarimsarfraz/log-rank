module

public import LogRank.ScaleTransfer.Segments

/-! Repeated gauge observations and the resulting bound on products. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H X : Type} [Fintype H] [Fintype X] {k b L t : ℕ} {M ε : ℝ}

def observations (N : Gauge H) (b : ℕ) : Gauge (Fin b → H) where
  J := N.J
  E j := Fin b → N.E j
  B j := powM b (N.B j)

lemma repeated_atom (N : Gauge H) (b : ℕ) {d : H → ℂ} (hd : d ∈ atoms N) :
    BlockAtom (observations N b) d 1 := by
  obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hd
  refine ⟨j,pw b u,?_,?_⟩
  · change cnorm (pw b u) ≤ 1
    rw [cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) hu
  intro v
  change opC (powM b (N.B j)) (pw b v) ⬝ᵥ pw b u = _
  rw [opC_powM,dot_pw,dot_adj]
  rfl

omit [Fintype X] in
lemma filtered_moment (N : Gauge H) (v : X → H → ℂ)
    (hb : 0 < b) (hM : 2 ≤ M) (hN : ∀ j, Bound (N.B j) (M-1)) (L k : ℕ) :
    Moment (fun x => filtered (observations N b) k (v x)) v 1 (atoms N) L k
      (M^(b*L)) := by
  intro d hd m hm r hr
  have hh : ∀ i, ReadGroup (observations N b) (r i) (fun u => (u ⬝ᵥ d i)^(r i))
      (M^b * 2^(r i)) := by
    intro i
    apply ReadGroup.repeat_atom (repeated_atom N b (hd i)) hb (by linarith only [hM]) _
      (by norm_num) (by rw [mul_one])
    exact (atom_bound hN (by linarith only [hM]) _ (hd i)).trans (by linarith)
  have hgr := group_cost hh
  rw [Fintype.card_fin,hr] at hgr
  have hread := hgr.read (k-m)
  rw [Nat.add_sub_of_le hm] at hread
  simpa only [Pi.one_apply,one_mul] using hread.pre v

lemma filtered_small (N : Gauge H) (hb : 0 < b)
    (hcard : (Fintype.card N.J:ℝ)*512 ≤ 4^b)
    {u : H → ℂ} (hu : N.admC u) (k : ℕ) :
    cnorm (filtered (observations N b) k u)^2 ≤ 1 + 1/256 := by
  have h : ∀ j : N.J, cnorm (opC (powM b (N.B j)) (pw b u)) ≤ 1 := by
    intro j
    rw [opC_powM,cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) (hu.2 j)
  exact block_small _ hb hcard hu.1 h k

lemma opC_block_le (T : Gauge (Fin b → H)) (k : ℕ) (u : (Fin k → H) → ℂ) :
    cnorm u ≤ cnorm (opC (blockRoot T k) u) := dom_c (block_dom _ _) _

/-- Sufficient numerical conditions for the two power estimates. -/
structure GaugeSize (q h : ℕ) (M : ℝ) (b k : ℕ) : Prop where
  radius : 2 ≤ M
  step : 0 < b
  cards : (h:ℝ)*512 ≤ 4^b
  fit : ∃ (L t : ℕ) (ε : ℝ),
    M^(t+2) ≤ 2^k ∧ 0 < ε ∧ 64*M^2*(q+1:ℝ)*ε ≤ 1 ∧
    64*(1+M)^2 ≤ ε^2 * (t+1:ℝ) ∧ 0 < (L:ℝ) ∧ 128*M^2 ≤ L ∧
    M^(b*L)*3^k ≤ 4^k

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {z : (∀ j, W j) → ℂ}

theorem filtered_power (h : GaugeSize (Fintype.card J) (Fintype.card N.J) M b k)
    (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    {u : X → ∀ j, W j → ℂ} {c : X → ℂ}
    (hn : cnorm (opC (blockRoot (observations N b) k) (copies (fun i => product (u i)) c k)) ≤ 1) :
    ‖copies (fun i => product (u i)) c k ⬝ᵥ pw k z‖ ≤ 16^k := by
  obtain ⟨L,t,ε,ht,he,hs,hε,hL,hML,hfit⟩ := h.fit
  refine gauge_power h.radius ht he hs hε hL hML hN hb hz htest ?_ ?_
  · exact (opC_block_le _ _ _).trans hn
  rw [copies,opC_mix] at hn
  have hM : 0 ≤ M := by linarith only [h.radius]
  have hm := filtered_moment N (fun i => product (u i)) h.step h.radius hN L k
  simpa only [Pi.one_apply,mul_one] using hm.raw hL (pow_nonneg hM _) hfit hn

end LogRank.ScaleTransfer.Coord
