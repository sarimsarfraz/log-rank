module
public import LogRank.TangentQuantum.Prepare
public import LogRank.TangentQuantum.Leibniz
public import LogRank.TangentQuantum.Dual
public import LogRank.TangentQuantum.Self

/-! All tangent estimates on the same choice of matched bands. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma Compressed.zero {r δ : ℝ} {f : X → Y → ℝ} (h : Compressed μ f r δ)
    (hr : r < 1) : rms μ f ≤ δ := by
  obtain ⟨I,i,A,hc,_,ht⟩ := h
  have hcard : Fintype.card I = 0 := by
    have hh := hc.trans_lt hr
    exact Nat.lt_one_iff.mp (by exact_mod_cast hh)
  let : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard
  have hz (v : I → ℝ) : A *ᵥ v = 0 := by ext; simp [mulVec,dotProduct]
  simpa only [hz,sub_zero] using ht


namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p
local notation "N" => size K D e m T δ
local notation "R" => testSize K D e m T δ
local notation "Q" => (N + 1/σ)


lemma produce (hC : 1 ≤ C) (hop : Operator C n) (u : Signal μ U) (a : Signal μ P)
    (h : Data u a K D e σ b m) :
    ∃ W : Matrix (X × U) X ℝ, Estimates u a W K D e b m T δ (2*C) (level n) := by
  obtain ⟨h₀,hU,hP,hDil,hname,hconst,hs,hs₁,hs₂,q,hq,hscore⟩ := h
  have hd : (0:ℝ) < Fintype.card U := (Real.rpow_pos_of_pos p.kp e).trans_le h₀
  have hu := Nat.cast_pos.mp hd
  obtain ⟨J,hj,he⟩ := named_track hname hconst (a.copies m)
  have hl : Lift (extra a (a.copies m)) (a.copies m) u J := fun x hx => (he x hx).symm
  obtain ⟨B,hB⟩ := hl.select hu p.oneB hj p.copiesLarge p.nameSize
    (by linarith only [hscore,hl.large,conditional u a m q hq])
  have prep {Y : Type} [Fintype Y] {g : X → Y → ℝ}
      (hy : (Fintype.card Y : ℝ) ≤ K^D) (hg : Named μ a.v g b) :=
    p.prepare B (p.program_copies a hu hU hy hP hs₁ hs₂) hu hl hj
      (named_track hg hconst (a.copies m))
  have hzero : rms μ (action (B.operator u) (fun _ (_ : Unit) => 1)) ≤ δ := by
    have hUnit : (Fintype.card Unit : ℝ) ≤ K^D := by
      rw [Fintype.card_unit,Nat.cast_one]
      exact Real.one_le_rpow (by linarith only [p.base]) p.dp.le
    apply le_trans _ (half_le_self p.pos.le)
    refine (prep hUnit hconst).1.zero ?_
    rw [Fintype.card_unit,Nat.cast_one,mul_one,div_lt_one hd]
    exact p.rad_internal.trans_lt (p.rank_lt.trans_le h₀)
  refine ⟨B.operator u, B.support u, B.self_test u rfl hd hB,?_,hzero,?_,?_,?_,?_⟩
  · intro Y _ g
    rw [raw,← p.Msqrt]
    exact B.raw_bound hd p.Mpos hl hj g
  · intro Y _ g hy _ hg
    obtain ⟨A,hA,hap⟩ := (prep hy hg).2
    have hf := p.control hop hu hU hDil hs hy (p.product_card hU hy) hA
    exact (B.relative_growth hf (named_track hg hconst (a.copies m))
      (half_pos p.pos).le hap).trans (p.relative_price hC (rms_nn _ _))
  · intro Y _ g hy _ hg
    exact (prep hy hg).1.mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (p.rad_rank (le_trans (by decide) (level_large n)))
        (Nat.cast_nonneg _)) hd.le) (half_le_self p.pos.le)
  · intro Y Z _ _ y z hfy hy hfz hz
    exact (leibniz_rms B p.copies hd p.Mpos hl hconst hy hz hfy hfz).trans
      ((add_le_add le_rfl hzero).trans (p.product_price hC))
  · intro V Y Z E _ _ _ _ f g A w H l _ hY hZ hE hfu hf hgu hg hA hH
    have hc := p.control hop hu hU hDil hs hZ hE (hA.mono p.rad_norm)
    exact (dual_estimate B p.copies p.oneB hconst hf hfu hg hgu hH hc w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.dual_price hC hY)
        hH.nn) (rms_nn _ _))

end Budget

end LogRank.TangentQuantum
