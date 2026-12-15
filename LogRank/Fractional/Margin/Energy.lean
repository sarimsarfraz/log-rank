module
public import LogRank.Fractional.Margin.Density

/-!
# A subgroup split with a uniform energy increase

Using right-translated subgroups avoids conjugating the period
subgroup. The updated right vectors are k ↦ v(kx) for some x, the
same on every child of the split. Invariance of the Gram matrix is
all that is needed for the energy identity.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {T D S : Finset G} {u v : G → V} {N δ τ : ℝ}

def cosetMean (v : G → V) (K : Subgroup G) (x : G) : V :=
  avg fun k : K => v (k.val*x)

lemma GroupGap.inner_global (h : GroupGap T u v N δ) (x : G) :
    ⟪v x,avg v⟫ = ‖avg v‖^2 := by
  have he (a : G) : ⟪v a,avg v⟫ = ⟪v 1,avg v⟫ := by
    rw [inner_avg,inner_avg,← avg_comp (Equiv.mulLeft a)]
    refine congrArg avg (funext fun y => ?_)
    simpa using h.invariant a 1 y
  rw [← real_inner_self_eq_norm_sq,avg_inner]
  simp_rw [he]
  rw [avg_const]

lemma GroupGap.energy (h : GroupGap T u v N δ) (K : Subgroup G) (x : G) :
    ‖avg v‖^2 + ‖cosetMean v K x - avg v‖^2 = ‖cosetMean v K x‖^2 := by
  have he : ⟪cosetMean v K x,avg v⟫ = ‖avg v‖^2 := by
    rw [cosetMean,avg_inner]
    simp_rw [h.inner_global]
    rw [avg_const]
  rw [norm_sub_sq_real,he]
  ring

lemma GroupGap.coset_average (h : GroupGap T u v N δ) (K : Subgroup G)
    (S : Finset G) (y : G) :
    avg (fun s : S => ⟪u y,cosetMean v K s.val⟫) =
      avg (fun k : K => ⟪u (y*k.val),avg (fun s : S => v s.val)⟫) := by
  simp_rw [cosetMean,inner_avg,h.balance]
  exact avg_swap _

lemma Profile.energy_gain (hp : Profile (fun x y => x*y ∈ T) S τ D)
    (h : GroupGap T u v N δ) (ht : τ ≤ δ/4) (hm : ¬ Minority T τ) :
    ∃ x, ‖avg v‖^2 + (δ/4)^2*N ≤ ‖cosetMean v (period D) x‖^2 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp.mixed hm
  have hb' := mem_compl.mp hb
  let : Nonempty S := hp.nonempty.to_subtype
  let K := period D
  have hd := h.dpos
  by_cases hu : ⟪u a, avg v⟫ ≤ δ/2*N
  · obtain ⟨x,hx⟩ := exists_ge_avg (fun s : S => ⟪u a,cosetMean v K s.val⟫)
    rw [h.coset_average] at hx
    have he : 3*δ/4*N ≤ ⟪u a,cosetMean v K x.val⟫ :=
      le_trans (le_avg (fun k : K => hp.high h.toGap ht ((k.property a).mpr ha))) hx
    refine ⟨x.val,?_⟩
    rw [← h.energy]
    refine add_le_add_right (inner_lower_bound (h.left a) (by positivity) ?_) _
    rw [inner_sub_right]
    linarith only [he,hu]
  obtain ⟨x,hx⟩ := exists_le_avg (fun s : S => ⟪u b,cosetMean v K s.val⟫)
  rw [h.coset_average] at hx
  have he : ⟪u b,cosetMean v K x.val⟫ ≤ δ/4*N :=
    hx.trans (avg_le (fun k : K => hp.low h.toGap ht (fun hb => hb' ((k.property b).mp hb))))
  by_cases hw : δ/2*N ≤ ⟪u b, avg v⟫
  · refine ⟨x.val,?_⟩
    rw [← h.energy,norm_sub_rev]
    refine add_le_add_right (inner_lower_bound (h.left b) (by positivity) ?_) _
    rw [inner_sub_right]
    linarith only [he,hw]
  exfalso
  have heq : ⟪u a,avg v⟫ = ⟪u b,avg v⟫ := by
    rw [inner_avg,inner_avg,← avg_comp (Equiv.mulLeft (a⁻¹*b))]
    refine congrArg avg (funext fun y => ?_)
    change ⟪u a,v (a⁻¹*b*y)⟫ = ⟪u b,v y⟫
    rw [h.balance,mul_inv_cancel_left]
  linarith

def indexBound (δ τ : ℝ) : ℝ := 2 * (τ⁻¹)^((rounds δ)^2)

theorem GroupGap.step (h : GroupGap T u v N δ) (ht : 0 < τ) (ht' : τ ≤ δ/4)
    (hm : ¬ Minority T τ) :
    ∃ (K : Subgroup G) (x : G), (K.index:ℝ) ≤ indexBound δ τ ∧
      ‖avg v‖^2 + (δ/4)^2*N ≤ ‖cosetMean v K x‖^2 := by
  obtain ⟨S,_,hs,hc,hp⟩ := h.terminal ht (by linarith only [ht',h.one]) univ univ_nonempty
  rw [card_univ] at hc
  obtain ⟨D,hd⟩ := hp.profile hs
  obtain ⟨x,hx⟩ := hd.energy_gain h ht' hm
  exact ⟨period D,x,hd.index h ht' ht hc,hx⟩

end LogRank.Fractional.Margin
