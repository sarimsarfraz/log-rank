module
public import LogRank.TangentQuantum.Expansion
public import LogRank.TangentQuantum.Naming
public import LogRank.TangentQuantum.PencilTail

/-! The weighted bilinear pairing and its estimates. -/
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


variable {R G q c : ℝ}

def Bands.weighted (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) : ℝ :=
  B.integral (fun z x y => (s.v x ⬝ᵥ s.v y) * ((A z *ᵥ f x) ⬝ᵥ g y))

lemma Bands.weighted_eq (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.weighted A f g = B.form (fun z => A z ⊗ₖ (1 : Mat S))
      (fun x => prodVec (f x) (s.v x)) (fun y => prodVec (g y) (s.v y)) := by
  rw [B.form_integral,weighted]
  apply B.integral_congr
  intro z x y _ _ _
  rw [kron_prodVec,one_mulVec,prod_dot,mul_comm]

lemma Bands.weighted_diff (A D : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.weighted A f g - B.weighted D f g = B.weighted (fun z => A z - D z) f g := by
  simp only [weighted,sub_mulVec,sub_dotProduct,mul_sub,B.integral_sub]

omit [DecidableEq S] in
lemma joint_rms (s : Signal μ S) (f : X → E → ℝ) :
    rms μ (fun x => prodVec (f x) (s.v x)) = rms μ f := by
  unfold rms
  exact congrArg Real.sqrt (μ.E_congr fun x hx => by rw [vnorm_prod,signal_norm s hx,mul_one])

lemma Bands.weighted_bound {A : X → Matrix Y E ℝ} (hG : 0 ≤ G)
    (hA : ∀ z, 0 < μ z → Op (A z) G) (f : X → E → ℝ) (g : X → Y → ℝ) :
    |B.weighted A f g| ≤ G * rms μ f * rms μ g := by
  rw [B.weighted_eq, ← joint_rms s f, ← joint_rms s g]
  apply B.form_bound hG
  exact fun z hz => by simpa only [mul_one] using (hA z hz).kron (Op.one S)

omit [DecidableEq S] [DecidableEq V] in
lemma Tracks.nn {g : X → Y → ℝ} (hg : Tracks t s g c) : 0 ≤ c := by
  obtain ⟨_,ha,_⟩ := hg
  exact ha.nn

lemma Bands.weighted_rare {A : X → Matrix Y E ℝ} {N : X → Prop} (hR : 0 ≤ R)
    (hA : ∀ z, 0 < μ z → Op (A z) R)
    (hN : ∀ z, 0 < μ z → ¬ N z → A z = 0) (hp : μ.prob N ≤ q)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |B.weighted A f g| ≤ R * rms μ f * (c * √q) := by
  rw [B.weighted_eq, ← joint_rms s f]
  refine (B.form_rare (N := N) hR ?_ ?_ _ hg).trans ?_
  · exact fun z hz => by simpa only [mul_one] using (hA z hz).kron (Op.one S)
  · exact fun z hz hn => by rw [hN z hz hn]; simp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) hg.nn)
    (mul_nonneg hR (rms_nn _ _))

lemma Bands.weighted_cut {A : X → Matrix Y E ℝ} (ha : Controlled μ A R G q)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |B.weighted A f g - B.weighted (cut G A) f g| ≤ R * rms μ f * (c * √q) := by
  rw [B.weighted_diff]
  exact B.weighted_rare ha.nonneg (fun _ hz => ha.rest hz)
    (fun _ _ hn => cut_eq (not_not.mp hn)) ha.tail f hg

end LogRank.TangentQuantum
