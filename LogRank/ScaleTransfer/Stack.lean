module

public import LogRank.ScaleTransfer.Concentration

/-!
# Simultaneous concentration of finitely many fields

A single unit vector stores the fields in disjoint blocks, a constant and
one padding coordinate. Contractions between blocks include all mixed tests.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W] [Fintype I]
  {μ : Law X} {K a L : ℝ}

def read (e : U ↪ V) : Matrix U V ℝ :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype U] in
lemma read_apply (e : U ↪ V) (v : V → ℝ) : read e *ᵥ v = v ∘ e := by
  ext i
  simp [read, mulVec, dotProduct]

lemma read_small (e : U ↪ V) : Small (read e) := by
  intro v
  rw [read_apply, dotProduct, dotProduct]
  have h : ∑ i ∈ univ.image e, v i * v i ≤ ∑ i, v i * v i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
  rw [sum_image (Function.Injective.injOn e.injective)] at h
  exact h

lemma mixed_of_read {u : X → U → ℝ} {w : X → W → ℝ}
    {v : X → V → ℝ} (hL : 0 ≤ L)
    (h : ∀ F : Mat V, Small F → Tails μ K a (fun x => L * quad F (v x)))
    {e : U ↪ V} {g : W ↪ V}
    (hu : ∀ x, u x = √L • (v x ∘ e))
    (hw : ∀ x, w x = √L • (v x ∘ g)) :
    Mixed μ K a u w := by
  intro B hB
  let F := (read e)ᵀ * (B * read g)
  have he : (fun x => u x ⬝ᵥ (B *ᵥ w x)) = fun x => L * quad F (v x) := by
    funext x
    rw [hu,hw,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc, mul_self_sqrt hL,quad]
    simp only [F, ← mulVec_mulVec, mv_dot (read e)ᵀ, transpose_transpose, read_apply]
  rw [he]
  exact h _ ((read_small e).transpose.comp (hB.comp (read_small g)))

/-- Common signal space for fields with different dimensions. -/
abbrev Packed (A : I → Type) := Bool ⊕ Sigma A

variable {A : I → Type} [∀ i, Fintype (A i)]

def slot (A : I → Type) (i : I) : A i ↪ Packed A where
  toFun j := Sum.inr ⟨i,j⟩
  inj' := by intro j k h; simpa using h

def constSlot (A : I → Type) : Unit ↪ Packed A where
  toFun _ := Sum.inl true
  inj' := fun _ _ _ => Subsingleton.elim _ _

def packedEnergy (I : Type) [Fintype I] : ℝ := 4 * (2 + (Fintype.card I : ℝ))

lemma energy_pos (I : Type) [Fintype I] : 0 < packedEnergy I := by
  unfold packedEnergy
  positivity

def pack (v : ∀ i, X → A i → ℝ) (x : X) (i : Packed A) : ℝ :=
  match i with
  | .inl true => 1
  | .inl false => √(packedEnergy I - 1 - ∑ j, v j x ⬝ᵥ v j x)
  | .inr ⟨j,k⟩ => v j x k

omit [Fintype X] in
lemma pack_size {v : ∀ i, X → A i → ℝ} {x : X}
    (hv : ∀ i, vnorm (v i x) ≤ 2) :
    pack v x ⬝ᵥ pack v x = packedEnergy I := by
  have hs : ∑ i, v i x ⬝ᵥ v i x ≤ ∑ _i : I, (2:ℝ)^2 :=
    sum_le_sum fun i _ => (vnorm_iff (by norm_num)).mp (hv i)
  have h : 0 ≤ packedEnergy I - 1 - ∑ j, v j x ⬝ᵥ v j x := by
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    unfold packedEnergy
    linarith
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sigma]
  simp only [pack,mul_self_sqrt h,one_mul]
  unfold dotProduct
  ring

lemma regularize_exact (μ : Law X) (v : ∀ i, X → A i → ℝ)
    (hv : ∀ i x, 0 < μ x → vnorm (v i x) ≤ 2) (hK : 0 < K) (a : ℝ) :
    ∃ ν : Law X, Change μ ν (16*K^a * packedEnergy I ^ 2 * log (Fintype.card (Packed A) : ℝ)) ∧
    (∀ i, Scalar ν K a (v i)) ∧ (∀ i j, Mixed ν K a (v i) (v j)) ∧
    ∀ i, Mixed ν K a (v i) (fun _ (_ : Unit) => 1) := by
  have hL := energy_pos I
  let s : Signal μ (Packed A) := {
    v := fun x => (√(packedEnergy I))⁻¹ • pack v x
    unit := by
      intro x hx
      rw [dot_scale, inv_pow, sq_sqrt hL.le, pack_size (fun i => hv i x hx), inv_mul_cancel₀ hL.ne'] }
  have hs (x : X) : √(packedEnergy I) • s.v x = pack v x :=
    smul_inv_smul₀ (sqrt_pos.mpr hL).ne' _
  have hr (i : I) (x : X) : v i x = √(packedEnergy I) • (s.v x ∘ slot A i) := by
    funext j
    exact (congrFun (hs x) (slot A i j)).symm
  have hc (x : X) : (fun _ : Unit => (1:ℝ)) =
      √(packedEnergy I) • (s.v x ∘ constSlot A) := by
    funext j
    exact (congrFun (hs x) (constSlot A j)).symm
  obtain ⟨ν,hν,ht⟩ := select_tests (a := a) s hK hL
  exact ⟨ν,hν,fun i => mixed_of_read hL.le ht (hr i) (hr i),
    fun i j => mixed_of_read hL.le ht (hr i) (hr j),
    fun i => mixed_of_read hL.le ht (hr i) hc⟩

end LogRank.ScaleTransfer
