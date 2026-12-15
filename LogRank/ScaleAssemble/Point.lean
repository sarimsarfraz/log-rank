module
public import LogRank.ScaleAssemble.Margins

/-! The extraction argument reduced to scalar inequalities and product transfer. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {p q C α : ℝ} {Lr Lp Lt : ℕ}

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

theorem extract_point
    (h : Margins K D R (Fintype.card I) (Fintype.card J) ξ τ α c C B d κ Q Lr Lp Lt)
    (hreg : Regularization Lr) (hprod : RegularProducts Lp) (htrans : ScaleJoin.Joined c C Lt)
    (hv : (Fintype.card V:ℝ) ≤ K^D) (hu : (Fintype.card U:ℝ) ≤ K^D)
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hA : Op A R) (hN : N.cost R (K^(10*gaugeRate α))) (hM : M.cost R (K^(10*gaugeRate α)))
    (hs : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)))
    (hr : Regular μ K α v u w t) (hd : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) :
    Goal μ A N M v K d := by
  have hn := output_nonempty h.tau hd
  have hv' : Bdd μ v 1 := fun x hx => (hs x hx).1
  have hu' : ∀ x, 0 < μ x → N.adm (u x) := fun x hx => (hs x hx).2.1
  have hw' : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1 := fun x hx => (hs x hx).2.2.1
  have hs' : Bdd μ (low t) 1 := fun x hx => (hs x hx).2.2.2.2.1
  obtain ⟨F,G,hF⟩ := family h.budget hreg hv' (fun x hx => (hu' x hx).1)
    hw' hs' hr hn hi hu h.small h.small_le hA h.one_cut
  have ha := (hF.op hA).mono h.all_cuts
  have he := hF.signal hd h.begin_error
  obtain ⟨ν,hν,hgood⟩ := hF.condition h.tau (by linarith [h.budget.size]) h.condition
    he hv' hu' hw' hs' ha
  have hg := hF.cost h.budget.room.two h.budget.room.pos h.op hN h.gauge
  have htest (x) (hx : 0 < ν x) := hs x (hν.ac x hx)
  obtain ⟨y,hy,hdet⟩ := h.transfer_step htrans hv hu hi ha hg hM (μ := ν)
    (v := v) (u := u) (w := w) (t := t) (fun x hx =>
      ⟨(htest x hx).1,(hgood x hx).1,(htest x hx).2.2.1,
        (htest x hx).2.2.2.1,(htest x hx).2.2.2.2,(hgood x hx).2⟩)
  obtain ⟨hy',hyG⟩ := (bundle_iff _ _ _).mp hy
  exact hF.finish hprod h.budget.room.two h.budget.one h.product_size hn hi
    h.compose h.prec h.end_error hν hy' hyG hdet

end LogRank.ScaleAssemble
