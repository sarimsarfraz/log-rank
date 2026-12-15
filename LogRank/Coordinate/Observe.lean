module
public import LogRank.Coordinate.Span

/-! A depth-d adaptive record has translate span at most M^(2d). -/
@[expose] public section
noncomputable section
namespace LogRank.Coordinate
open Finset Module Charts
open scoped Classical

variable {G H A B : Type} [Group G] [Group H] {d e M : ℕ}

def mask {Q : Type} [Group Q] (q : G →* Q) (z : Q) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun u g := if q g = z then u g else 0
  map_add' x y := by ext g; simp [ite_add_ite]
  map_smul' c x := by ext g; simp [mul_ite]

variable [Fintype G]

theorem Reads.space {f : G → A} (hf : Reads M d f) (hm : 1 ≤ M) :
    ∃ W : Space G, (∀ a : G, ∀ F : A → ℂ, (fun g => F (f (a*g))) ∈ W) ∧
      finrank ℂ W ≤ (M^2)^d := by
  induction hf with
  | pure x =>
    let V : Unit → G → ℂ := fun _ _ => 1
    refine ⟨Submodule.span ℂ (Set.range V),fun a F => ?_,?_⟩
    · refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun _ => F x,?_⟩
      ext g
      simp [V]
    · exact (finrank_range_le_card V (R := ℂ)).trans (by simp)
  | weaken _ h ih =>
    obtain ⟨W,hw,hW⟩ := ih
    exact ⟨W,hw,hW.trans (Nat.pow_le_pow_right (by positivity) h)⟩
  | @step Q _ _ n u q hq L _ he ih =>
    choose V hv hV using ih
    let U (z : Q × Q) := (V z.1).map (mask q z.2)
    have hU z : finrank ℂ (U z) ≤ (M^2)^n :=
      (Submodule.finrank_map_le _ _).trans (hV _)
    obtain ⟨W,hw,hW⟩ := sum_space U hU
    refine ⟨W,?_,?_⟩
    · intro a F
      have h (z : Q) : mask q z (fun g => F (L (q a*z) (a*g))) ∈ W :=
        hw (q a*z,z) (Submodule.mem_map_of_mem (hv _ a F))
      have hsum : (fun g => F (u (a*g))) =
          ∑ z, mask q z (fun g => F (L (q a*z) (a*g))) := by
        ext g
        simp only [Finset.sum_apply,mask,LinearMap.coe_mk,AddHom.coe_mk]
        simp [he (a*g),map_mul]
      rw [hsum]
      exact Submodule.sum_mem _ fun z _ => h z
    · rw [pow_succ']
      rw [Fintype.card_prod,← pow_two] at hW
      exact hW.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2))

theorem Reads.width {ι κ : Type} {f : G → A} (hf : Reads M d f) (hm : 1 ≤ M)
    (F : A → Matrix ι κ ℂ) : Width (fun g => F (f g)) ((M^2)^d) := by
  obtain ⟨W,h,hW⟩ := hf.space hm
  exact ⟨W,fun a i j => h a fun x => F x i j,hW⟩

end LogRank.Coordinate
