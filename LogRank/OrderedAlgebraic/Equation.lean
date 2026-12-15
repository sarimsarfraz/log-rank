module

public import LogRank.OrderedAlgebraic.VarietySpec

/-!
# Polynomial equations as linear forms on the lifted vectors
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

variable {ι : Type}

lemma append_axis (q : Axis V t) (u : Axis V k) (z : V) :
    lift (t+k) z (Fin.append q u) = lift t z q * lift k z u := by
  unfold lift
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- Repeated coordinate projections realize each monomial of exact degree. -/
lemma axis_monomial (d : ι →₀ ℕ) :
    ∃ q : Axis (ι → ℝ) (d.sum fun _ n => n),
      ∀ z : ι → ℝ, lift _ z q = d.prod fun i n => z i ^ n := by
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    refine ⟨0,?_⟩
    intro z
    simp [lift]
  | add f g hf hg =>
    obtain ⟨q,hq⟩ := hf
    obtain ⟨u,hu⟩ := hg
    rw [Finsupp.sum_add_index' (by simp) (by simp)]
    refine ⟨Fin.append q u,fun z => ?_⟩
    rw [append_axis,hq,hu,Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add])]
  | single a n =>
    rw [Finsupp.sum_single_index rfl]
    refine ⟨fun _ => (LinearMap.proj a,0),fun z => ?_⟩
    rw [Finsupp.prod_single_index (by simp)]
    simp [lift]

lemma axis_le (d : ι →₀ ℕ) (ht : d.sum (fun _ n => n) ≤ t) :
    ∃ q : Axis (ι → ℝ) t, ∀ z : ι → ℝ, lift t z q = d.prod fun i n => z i ^ n := by
  obtain ⟨q,hq⟩ := axis_monomial d
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  let u : Axis (ι → ℝ) b := fun _ => (0,1)
  refine ⟨Fin.append q u,fun z => ?_⟩
  rw [append_axis,hq]
  simp [u,lift]

/-- Evaluation of every multivariate polynomial of total degree at most t
is an ordinary linear functional on the lifted vector. -/
theorem equation (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ t) :
    ∃ L : (Axis (ι → ℝ) t → ℝ) →ₗ[ℝ] ℝ,
      ∀ z, L (lift t z) = MvPolynomial.eval z p := by
  have h (d : ι →₀ ℕ) (hd : d ∈ p.support) :=
    axis_le d ((MvPolynomial.le_totalDegree hd).trans hp)
  choose! q hq using h
  let L (d : ι →₀ ℕ) : (Axis (ι → ℝ) t → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (q d)
  refine ⟨∑ d ∈ p.support, p.coeff d • L d,fun z => ?_⟩
  have he := congrArg (MvPolynomial.eval z) p.as_sum
  rw [he,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun d hd => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,MvPolynomial.eval_monomial]
  exact congrArg (p.coeff d * ·) (hq d hd z)

theorem LineFree.of_variety {s : ℕ → X → Y → ι → ℝ}
    (h : OnVariety s t m) : LineFree s t m := by
  intro x y z v hv
  obtain ⟨P,he,hP⟩ := h x y
  refine hP z v fun a p hp => ?_
  obtain ⟨L,hL⟩ := equation p (he p hp).1
  have hs : pathSpan s t m x y ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (hL _).trans ((he p hp).2 _ (Nat.le_of_lt_succ j.isLt))
  rw [← hL]
  exact LinearMap.mem_ker.mp (hs (hv a))

#print axioms equation
#print axioms LineFree.of_variety

end LogRank.OrderedAlgebraic
