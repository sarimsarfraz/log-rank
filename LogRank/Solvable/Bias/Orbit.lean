module
public import LogRank.Interaction.Solvable.Vector
public import LogRank.GroupFourier.Eigen

/-!
# Stabilizers of vectors in a small orbit

Each translated vector has a stabilizer whose index is at most the
size of the original orbit. Applied to a supported irreducible in a
solvable group, this gives an absolute bound in terms of the matrix
rank, without any restriction on the size of the representation image.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table Nilpotent Interaction.Solvable Real Finset
open scoped InnerProductSpace ComplexConjugate Matrix Classical

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  (U : URep G ι) (v : ι → ℂ)

def fixer : Subgroup G where
  carrier := {g | act U g v = v}
  one_mem' := act_one U v
  mul_mem' := by
    intro g h hg hh
    change act U (g*h) v = v
    rw [act_mul, show act U h v = v from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change act U g⁻¹ v = v
    calc
      _ = act U g⁻¹ (act U g v) := by rw [show act U g v = v from hg]
      _ = v := by rw [← act_mul, inv_mul_cancel, act_one]

def point (g : G) : EuclideanSpace ℂ ι := WithLp.toLp 2 (act U g v)

lemma point_apply (g : G) (i : ι) : point U v g i = act U g v i := rfl

lemma point_fix (x g : G) (t : fixer U (act U x v)) :
    point U v (g * (t:G) * x) = point U v (g*x) := by
  unfold point
  rw [mul_assoc, act_mul, act_mul, show act U t (act U x v) = act U x v from t.property,
    ← act_mul]

lemma point_inner (g h x : G) :
    ⟪point U v (h*x), point U v (g*x)⟫_ℂ =
      ⟪point U v x, point U v (h⁻¹*g*x)⟫_ℂ := by
  simp only [point, EuclideanSpace.inner_toLp_toLp]
  rw [dotProduct_comm, dotProduct_comm _ (star (act U x v))]
  rw [← Nilpotent.unitary U h⁻¹, ← act_mul, ← act_mul, inv_mul_cancel_left, mul_assoc]

lemma point_norm (g : G) : ‖point U v g‖ = ‖WithLp.toLp 2 v‖ := by
  have hi : ⟪point U v g,point U v g⟫_ℂ = ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℂ :=
    by
      simp only [point, EuclideanSpace.inner_toLp_toLp]
      rw [dotProduct_comm, dotProduct_comm v (star v)]
      exact Nilpotent.unitary U g v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖point U v g‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow]
    exact hi
  nlinarith only [hs, norm_nonneg (point U v g), norm_nonneg (WithLp.toLp 2 v)]

lemma fixer_index [Finite G] (x : G) :
    (fixer U (act U x v)).index ≤ Nat.card (orbit U v) := by
  let H := fixer U (act U x v)
  let F (c : G ⧸ H) : orbit U v := ⟨_, c.out * x, rfl⟩
  have hi : Function.Injective F := by
    intro c d hh
    have he : act U (c.out * x) v = act U (d.out * x) v := congrArg Subtype.val hh
    have hk : c.out⁻¹ * d.out ∈ H := by
      change act U (c.out⁻¹ * d.out) (act U x v) = act U x v
      rw [← act_mul, mul_assoc, act_mul, ← he, ← act_mul, inv_mul_cancel_left]
    exact (Quotient.out_eq c).symm.trans ((QuotientGroup.eq.mpr hk).trans (Quotient.out_eq d))
  rw [Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective F hi


/-- A bound in bits for the index of each translated vector stabilizer. -/
def biasCost (r : ℕ) : ℝ := vectorCost (2*r^2) r / log 2

lemma biasCost_nonneg (r : ℕ) : 0 ≤ biasCost r := by
  unfold biasCost vectorCost orderCost
  have := log_natCast_nonneg r
  have := log_natCast_nonneg (2*r^2)
  have : 0 ≤ log 2 := log_nonneg (by norm_num)
  dsimp
  positivity

variable {A : Type} [Fintype A] [Fintype G] [Group.IsSolvable G]
  (P : Table G A) (f : G → Bool) {r : ℕ}

theorem supported_vector (hr : (productMatrix f).rank ≤ r)
    (a : A) (ha : a ∈ P.active (value f)) :
    ∃ v : Fin (P.dim a) → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      ∀ x : G, bits (fixer (P.rep a) (act (P.rep a) x v)).index ≤ biasCost r := by
  have hd := ((single_le_sum (fun i _ => Nat.zero_le (P.dim i)) ha).trans
    (P.degree_le_real_rank f)).trans hr
  let : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  obtain ⟨v,hv,hc⟩ := small_unit_vector (P.rep a) (2*r^2) fun g c v hv he =>
    (P.eigen_order f a ha g c v hv he).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  rw [Fintype.card_fin] at hc
  refine ⟨v, hv, fun x => div_le_div_of_nonneg_right ?_ (log_nonneg (by norm_num))⟩
  exact ((log_mono_nat Subgroup.index_pos (fixer_index _ _ x)).trans hc).trans
    (add_le_add (log_mono_nat (P.pos a) hd)
      (orderCost_mono (log_natCast_nonneg _) (P.pos a) hd))

end LogRank.Solvable
