module
public import LogRank.TangentOptimize.Realizes

/-! Approximating the marked test after a programmed linear operation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


structure Models (μ : Law X) (A : X → Matrix Y Z ℝ) (K W : ℝ) : Prop where
  scale : 2 ≤ W
  bound : ∀ x, 0 < μ x → Op (A x) W
  close : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : X → Matrix Y Z ℝ,
    Realizes μ B K W (W/δ) ∧ ∀ x, 0 < μ x → Op (A x - B x) δ

variable {A B : X → Matrix Y Z ℝ} {z t : X → U × Z → ℝ}
  {K W W' M δ ε : ℝ} {ν : Law X}

lemma Realizes.models (h : Realizes μ A K W W) (hk : 1 ≤ K) (hw : 2 ≤ W) :
    Models μ A K W := by
  refine ⟨hw,fun _ hx => h.bound hx,fun δ hd hd' => ⟨A,h.mono hk le_rfl ?_,fun _ _ => ?_⟩⟩
  · rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right (by linarith) hd'
  · rw [sub_self]
    exact (Op.zero _ _).mono hd.le

lemma Models.restrict (h : Models μ A K W) (hν : ν.AC μ) : Models ν A K W := by
  refine ⟨h.scale,fun _ hx => h.bound _ (hν _ hx),fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close δ hd hd'
  exact ⟨F,hf.restrict hν,fun x hx => he x (hν _ hx)⟩

lemma Models.mono (h : Models μ A K W) (hk : 1 ≤ K) (hw : W ≤ W') : Models μ A K W' := by
  refine ⟨h.scale.trans hw,fun _ hx => (h.bound _ hx).mono hw,fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close δ hd hd'
  exact ⟨F,hf.mono hk hw (div_le_div_of_nonneg_right hw hd.le),he⟩

omit [Fintype X] [Fintype U] [Fintype Y] in
lemma move_diff (A B : X → Matrix Y Z ℝ) (z t : X → U × Z → ℝ) (x : X) :
    move A z x - move B t x = move (fun y => A y - B y) z x +
      move B (fun y => z y - t y) x := by
  ext i
  simp only [move,liftField, Matrix.sub_apply, Pi.sub_apply,Pi.add_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma move_close (ha : ∀ x, 0 < μ x → Op (A x - B x) δ)
    (hb : ∀ x, 0 < μ x → Op (B x) W) (hz : Bdd μ z M)
    (ht : Bdd μ (fun x => z x - t x) ε) :
    Bdd μ (fun x => move A z x - move B t x) (δ*M+W*ε) := by
  have hh := (move_bdd (A := fun x => A x - B x) ha hz).add (move_bdd hb ht)
  intro x hx
  dsimp only
  rw [move_diff]
  exact hh x hx

omit [Fintype X] in
lemma rotation_after (A : Matrix (Y × S) (Z × S) ℝ) (B : Matrix (Z × P) (U × P) ℝ)
    (s : X → S → ℝ) (t : X → P → ℝ) (x : X) :
    move (fun x => evaluate A (s x)) (rotation B t (seed X U)) x =
      rotation (joined A B) (fun y => prodVec (s y) (t y)) (seed X U) x := by
  simp only [rotation_eval,joined_eval]
  exact congrFun (lift_move (evaluate A (s x)) (fun i => evaluate B (t i)) (seed X U)) x

lemma Models.transport (h : Models μ A K W) (hz : Certificate μ z K M) :
    Certificate μ (move A z) K (4*W*M) := by
  have hw := h.scale
  have hm := hz.2.1
  have hk : 1 ≤ K := by linarith only [hz.1]
  have hwm : W*M ≤ 4*W*M := by nlinarith
  refine ⟨hz.1,by nlinarith,(move_bdd h.bound hz.2.2.1).mono hwm,fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close (δ/(2*M)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨P,i,t,B,hc,hb,ht⟩ := hz.2.2.2 (δ/(2*W)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hh := move_close he (fun _ hx => hf.bound hx) hz.2.2.1 ht
  obtain ⟨S,j,s,C,hdim,ho,heq⟩ := hf
  refine ⟨S × P,_,s.prod t,joined C B,?_,(joined_op ho hb).mono hwm,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    have hp : 0 < K := by linarith only [hk]
    refine (mul_le_mul hdim hc (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    congr 1
    field_simp
    ring
  · rw [show δ/(2*M)*M + W*(δ/(2*W)) = δ by field_simp; ring] at hh
    intro x hx
    have hp := hh x hx
    have hs : move F (rotation B t.v (seed X U)) x =
        move (fun y => evaluate C (s.v y)) (rotation B t.v (seed X U)) x := by
      rw [move,heq x hx]
      rfl
    dsimp only at hp
    rw [hs, rotation_after] at hp
    exact hp

end LogRank.TangentOptimize
