module

public import LogRank.ScaleTransfer.Adapted

/-!
# The product filter

One real contraction represents every admissible complex product on
its adjoint side. On real inputs with small product tests its value on
the k-th power is bounded by a fixed exponential.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {J : Type} [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {k b : ℕ} {M : ℝ}

lemma real_dual_bound {v : H → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u, vnorm u ≤ 1 → |u ⬝ᵥ v| ≤ r) : vnorm v ≤ r := by
  rcases (vnorm_nn v).eq_or_lt with hz|hp
  · exact hz ▸ hr
  have hu := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rwa [smul_dotProduct,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hp.ne',
    abs_of_pos hp] at hu

def productSpan (W : J → Type) (k : ℕ) :
    Submodule ℂ ((Fin k → ∀ i, W i) → ℂ) :=
  Submodule.span ℂ (Set.range fun u : ∀ i, W i → ℂ => pw k (product u))

omit [∀ j, Fintype (W j)] in
lemma mem_productSpan (w : ∀ i, W i → ℂ) (k : ℕ) :
    pw k (product w) ∈ productSpan W k := Submodule.subset_span ⟨w,rfl⟩

omit [∀ j, Fintype (W j)] in
lemma mem_star_productSpan (w : ∀ i, W i → ℂ) (k : ℕ) :
    star (pw k (product w)) ∈ productSpan W k := by
  have hs : star (product w) = product (fun i => star (w i)) := by
    funext a
    simp only [product,Pi.star_apply,Complex.star_def,map_prod]
  rw [star_pw,hs]
  exact mem_productSpan _ _

lemma productSpan_copies {x : (Fin k → ∀ i, W i) → ℂ} (hx : x ∈ productSpan W k) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ∀ i, W i → ℂ) (c : I → ℂ),
      x = copies (fun i => product (u i)) c k := by
  let s := Set.range fun u : ∀ i, W i → ℂ => pw k (product u)
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) s).mp
    (IsNoetherian.noetherian _)
  have htu : ∀ a : t, ∃ u : ∀ i, W i → ℂ, pw k (product u) = a.val :=
    fun a => ht a.property
  choose u hu using htu
  change x ∈ Submodule.span ℂ s at hx
  rw [he] at hx
  obtain ⟨c,_,hc⟩ := Submodule.mem_span_finset.mp hx
  refine ⟨t,inferInstance,u,fun a => c a.val,?_⟩
  simp only [copies,mix,hu]
  exact hc.symm.trans (sum_subtype t (p := fun a => a ∈ t) (fun _ => Iff.rfl) _)

variable {N : Gauge (∀ i, W i)}

/-- A single map with an adjoint lift for every admissible product. -/
structure ProductFilter (N : Gauge (∀ i, W i)) (M : ℝ) (k : ℕ)
    (V : Mat (Fin k → ∀ i, W i)) : Prop where
  small : Small V
  source : ∀ w, N.admC (product w) → ∃ u, cnorm u ≤ 2 ∧ opC Vᵀ u = pw k (product w)
  test : ∀ z : (∀ i, W i) → ℝ, vnorm z ≤ M-1 → Tests N (lift z) (1/64) →
    vnorm (V *ᵥ powR k z) ≤ 16^k

lemma adapted_block (T : Gauge (Fin b → H)) (k : ℕ)
    (S : Submodule ℝ ((Fin k → H) → ℝ)) :
    ∃ P, Adapted (blockRoot T k) S P :=
  adapted_exists S (block_dom T k)

theorem product_filter (h : GaugeSize (Fintype.card J) (Fintype.card N.J) M b k)
    (hN : ∀ j, Bound (N.B j) (M-1)) :
    ∃ V, ProductFilter N M k V := by
  by_cases hb : ∃ w, N.admC (product w)
  · let Q := productSpan W k
    let B := blockRoot (observations N b) k
    obtain ⟨P,hp⟩ := adapted_block (observations N b) k (realSection Q)
    refine ⟨Pᵀ,hp.small.transpose,?_,?_⟩
    · intro w hw
      have hh := realSection.parts (mem_productSpan w k) (mem_star_productSpan w k)
      refine ⟨opC B (pw k (product w)),?_,?_⟩
      · exact le_of_sq_le_sq ((filtered_small N h.step h.cards hw k).trans (by norm_num))
          (by norm_num)
      rw [transpose_transpose]
      exact hp.fix_complex hh.1 hh.2
    intro z hz ht
    apply real_dual_bound (by positivity)
    intro u hu
    rw [mv_dot,transpose_transpose,← Real.norm_eq_abs,← Complex.norm_real,
      ← dot_lift,lift_pow]
    obtain ⟨I,_,w,c,he⟩ := productSpan_copies (W := W) (k := k)
      (x := lift (P *ᵥ u)) (hp.range u)
    rw [he]
    refine filtered_power h hN hb (by rwa [cnorm_lift]) ht ?_
    rw [← he,opC_lift,cnorm_lift,mulVec_mulVec]
    exact (show vnorm ((B*P) *ᵥ u) ≤ vnorm u from sqrt_le_sqrt (hp.cap u)).trans hu
  refine ⟨0,?_,fun w hw => False.elim (hb ⟨w,hw⟩),?_⟩
  · intro v
    rw [zero_mulVec,zero_dotProduct]
    exact dot_nn _
  intro z _ _
  rw [zero_mulVec,vnorm,zero_dotProduct,sqrt_zero]
  positivity

end LogRank.ScaleTransfer.Coord
