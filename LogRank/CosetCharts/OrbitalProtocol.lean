module

public import LogRank.CosetCharts.Orbital
public import LogRank.CosetCharts.OrbitalSpec
public import LogRank.CosetCharts.Protocol
public import LogRank.GroupProtocol.Step

/-!
# Communication from a single local action
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open Subgroup Chief MulAction Real
open scoped Classical

variable {G Q X : Type} [Group G] [Group Q] {B : ℝ}

variable [Fintype G] {r c : ℕ}

theorem LocalBound.profile [Finite X] [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X]
    {x y : X} (h : LocalBound G x y B) (hxy : x ≠ y) :
    Profile (stabilizer G x) (max B 36) := by
  rcases h with hs|⟨hc,hn⟩
  · exact (point_profile_of_size G hxy).mono (hs.trans (le_max_left _ _))
  have hp : Profile (localGroup G x y) (max B 36) :=
    Composition.to_profile hc (le_max_left _ _) (le_max_right _ _)
  have he := point_profile_of_orbit hxy hp
  rwa [max_eq_left (hn.trans (le_max_left B 36))] at he

theorem OrbitalFactor.toAdmit (h : OrbitalFactor G r c B) : Admit G r (c+2) (max B 36) := by
  obtain ⟨X,_,_,_,_,x,y,hxy,hb,hi⟩ := h
  exact Admit.of_index (hb.profile hxy) hi

/-- Pay two ceiling-logarithmic terms without putting the subgroup index into
the rank bound. -/
theorem by_cosets (M : Subgroup G) (hp : Profile M (max B 36)) (f : G → Bool) :
    ∃ k : ℕ, Protocol (fun a b => f (a*b)) k ∧
      (k:ℝ) ≤ 2 * (Nat.clog 2 M.index:ℝ) + max (B^5668) (Composition.cost (productMatrix f).rank) := by
  let C := max (B^5668) (Composition.cost (productMatrix f).rank)
  have hc : 0 ≤ C := le_max_of_le_right (exp_pos _).le
  refine ⟨⌊C⌋₊ + Nat.clog 2 M.index + Nat.clog 2 M.index,
    GroupProtocol.row_protocol f 1 M _ ?_,?_⟩
  · intro v
    obtain ⟨k,hk,hk'⟩ := communicate hp (fun m : M => f (1 * m * v))
      (product_rank_restriction f 1 v M)
    exact hk.mono (Nat.le_floor hk')
  · rw [Nat.cast_add,Nat.cast_add]
    change _ ≤ _ + C
    linarith only [Nat.floor_le hc]

theorem orbital_two_thirds : OrbitalTwoThirds := by
  intro G X _ _ _ _ _ _ x y hxy B h f
  obtain ⟨k,hk,hc⟩ := by_cosets (stabilizer G x) (h.profile hxy) f
  rw [index_stabilizer,(isPretransitive_iff_orbit_eq_univ x).mp
    (inferInstance : IsPretransitive G X),Set.ncard_univ] at hc
  exact ⟨k,hk,hc⟩

theorem orbital_product_two_thirds : OrbitalProductTwoThirds := by
  intro I _ _ S _ _ c B f h
  exact (Admit.pi (fun i => (h i).toAdmit)).protocol f le_rfl id id

#print axioms orbital_two_thirds
#print axioms orbital_product_two_thirds

end LogRank.CosetCharts
