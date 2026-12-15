module
public import LogRank.TangentQuantum.Realize

/-! Coherent form of the tangent on a field decoded from the larger program. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


def Tracks (t : Signal μ V) (s : Signal μ S) (f : X → Y → ℝ) (L : ℝ) :=
  Named μ t.v (fun x => prodVec (f x) (s.v x)) L

omit [Fintype Y] in
lemma Bands.decoded (u : Signal μ U) (A : Matrix (Y × S) V ℝ) (f : X → Y → ℝ)
    (ha : ∀ x, 0 < μ x → prodVec (f x) (s.v x) = A *ᵥ t.v x)
    (x : X) (a : U) (y : Y) (j : S) :
    (A *ᵥ B.emit u x a) (y,j) =
      μ.E (fun z => B.kernel u a x z * (s.v z j * f z y)) := by
  simp only [mulVec_apply, dotProduct, Bands.emit, ← Law.E_mul_left, ← E_finset]
  refine μ.E_congr fun z hz => ?_
  have he : s.v z j * f z y = (A *ᵥ t.v z) (y,j) := by
    rw [← ha z hz]
    exact mul_comm _ _
  rw [he,mulVec_apply,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def Bands.circuit [DecidableEq U] (J : Matrix (U × S) V ℝ)
    (A : Matrix (Y × S) V ℝ) : Matrix (U × Y × S) S ℝ :=
  (1000 * √d) • after A (B.physical J)

omit [Fintype Y] in
lemma Bands.circuit_eq [DecidableEq U] (h : Lift t s u J)
    (A : Matrix (Y × S) V ℝ) (f : X → Y → ℝ)
    (ha : ∀ x, 0 < μ x → prodVec (f x) (s.v x) = A *ᵥ t.v x) :
    TangentQuantum.action (B.operator u) f =
      observe (B.circuit J A) s s.v := by
  rw [circuit,observe_scale]
  ext x i
  rcases i with ⟨a,y⟩
  rw [B.action_sum]
  simp only [Pi.smul_apply, smul_eq_mul, observe, coherent, contract, regroup_act,
    after_apply, B.physical_apply h, ← B.decoded u A f ha]
  rfl

def circuitCost (M b : ℝ) : ℝ := 1000 * M * b^4

lemma Bands.circuit_control [DecidableEq U] (hcard : d = Fintype.card U)
    (hd : 0 < d) (hm : 0 < M) (hj : Op J (b^2))
    {A : Matrix (Y × S) V ℝ} (ha : Op A (b^2)) :
    Op (√(Fintype.card U : ℝ) • tilt (B.circuit J A)) (circuitCost M b) := by
  have ht := (B.physical_bound hd hm hj).scale (Real.sqrt_nonneg (Fintype.card U : ℝ))
  have hw := (after_bound ha ht).scale (by positivity : 0 ≤ 1000 * √d)
  rw [circuit, tilt_scale, smul_comm]
  rw [← hcard, show 1000 * √d * (b^2 * (√d * (M/d*b^2))) = circuitCost M b by
    unfold circuitCost
    rw [show 1000 * √d * (b^2 * (√d * (M/d*b^2))) =
      1000 * (√d * √d) * b^4 * M / d by ring, Real.mul_self_sqrt hd.le]
    field_simp] at hw
  rw [← hcard]
  exact hw

lemma Bands.realized (h : Lift t s u J) (hcard : d = Fintype.card U)
    (hd : 0 < d) (hm : 0 < M) (hj : Op J (b^2))
    {f : X → Y → ℝ} (hf : Tracks t s f (b^2)) :
    ∃ A : Matrix (U × Y × S) S ℝ, TangentQuantum.action (B.operator u) f =
      observe A s s.v ∧ Op A (circuitCost M b) ∧
        Op (√(Fintype.card U : ℝ) • tilt A) (circuitCost M b) := by
  obtain ⟨A,ha,he⟩ := hf
  have ht := B.circuit_control hcard hd hm hj ha
  exact ⟨_, B.circuit_eq h A f he, op_by_tilt ht,ht⟩

end LogRank.TangentQuantum
