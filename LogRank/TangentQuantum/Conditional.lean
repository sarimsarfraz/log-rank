module
public import LogRank.TangentQuantum.Coupling

/-! The logarithmic mean of the spectral coupling from conditional subadditivity. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def constantMark (μ : Law X) : Signal μ Unit :=
  ⟨fun _ _ => 1, fun _ _ => by simp [dotProduct]⟩

variable [DecidableEq U] [DecidableEq S] [DecidableEq V]
  {t : Signal μ V} {s : Signal μ S} {u : Signal μ U} {J : Matrix (U × S) V ℝ}

lemma Lift.entropy (h : Lift t s u J) :
    ∑ i, (∑ j, coupling t s u i j) * log (mass t i) ≤ -(u.prod s).H := by
  let B := push (Prod.mk () : U × S → Unit × U × S)
  have he : Function.Injective (Prod.mk () : U × S → Unit × U × S) :=
    fun _ _ h => (Prod.mk.inj h).2
  have ht : Lift t (u.prod s) (constantMark μ) (B * J) := by
    intro x hx
    rw [← mulVec_mulVec, h x hx]
    ext i
    rcases i with ⟨⟨⟩,i⟩
    simp [B, push, mulVec, dotProduct, prodVec, constantMark, Signal.prod, pairVec]
  have hh := spectral_log t (u.prod s) (coupling t (u.prod s) (constantMark μ))
    (coupling_nn _ _ _) (coupling_zero _ _ _) ht.columns (coupling_rows _ _ _)
  simp only [ht.row_mass,← mulVec_mulVec,B,push_mulVec_dot he] at hh
  simpa only [h.row_mass] using hh

lemma joint_ge (u : Signal μ U) (s : Signal μ S) :
    s.H ≤ (u.prod s).H := by
  have h : Lift (u.prod s) s u 1 := fun _ _ => by rw [one_mulVec]; rfl
  have hh := spectral_log (u.prod s) s (coupling (u.prod s) s u)
    (coupling_nn _ _ _) (coupling_zero _ _ _) h.columns (coupling_rows _ _ _)
  simp only [h.row_mass,one_mulVec,axis_unit,mul_one] at hh
  exact neg_le_neg_iff.mp (show -(u.prod s).H ≤ -s.H from by
    rw [Signal.H,State.H,neg_neg]
    exact hh)

lemma conditional (u : Signal μ U) (p : Signal μ S) (m q : ℕ) (hq : 1 ≤ q) :
    (u.copies q).H / q - 2*m*log (Fintype.card S : ℝ)/q ≤
      (u.prod (p.copies m)).H - (p.copies m).H := by
  have hh := u.S_cond p 1 m q
  have hr := joint_ge (p.copies m) (u.copies q)
  have hs : u.S p q m = ((p.copies m).prod (u.copies q)).H :=
    Signal.H_pull _ _ (Equiv.prodComm _ _) (fun x i => mul_comm _ _)
  have hc : u.S p 1 m = (u.prod (p.copies m)).H := by
    refine Signal.H_pull _ _
      ((Equiv.funUnique (Fin 1) U).prodCongr (Equiv.refl _)) ?_
    intro x i
    change (∏ k : Fin 1, u.v x (i.1 k)) * (p.copies m).v x i.2 =
      u.v x (i.1 default) * (p.copies m).v x i.2
    simp
  have hdim := (p.copies m).H_le
  rw [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow, Real.log_pow] at hdim
  rw [mul_one, hs, hc, Signal.S_right] at hh
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [← sub_div, div_le_iff₀ hp]
  linarith only [hh,hr,hdim,(p.copies m).H_nonneg]

lemma Lift.entropy_defect (h : Lift t s u J) :
    ∑ i, ∑ j, coupling t s u i j *
        (log (Fintype.card U : ℝ) + log (mass t i) - log (mass s j)) ≤
      log (Fintype.card U : ℝ) - ((u.prod s).H - s.H) := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul]
  have he : ∑ i, ∑ j, coupling t s u i j * log (mass s j) = -s.H := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,h.columns,Signal.H,State.H,neg_neg]
    rfl
  rw [he,h.total,one_mul]
  linarith only [h.entropy]

end LogRank.TangentQuantum
