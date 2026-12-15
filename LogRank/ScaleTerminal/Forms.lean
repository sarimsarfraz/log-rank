module
public import LogRank.ScaleTerminal.Ready

/-! Polynomial forms on the entire tape and the expression for an individual tag. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Source
variable {X W : Type} [Fintype X] {F : Collection X} {p : ℕ}
  (S : Source X F.Z p) (T : Tape X F.Z p) (μ : Law X) (b : Pass)

abbrev next := smaller F (S.pool T) μ b

def expression (i : F.L) : T.Tag → Expansion (S.next T μ b) (F.U i)
  | none => (S.active T).expansion μ b i (S.point T)
  | some none => retainedExpansion F (S.pool T) μ b i
  | some (some ⟨j,y⟩) => (S.recorded T j).expansion μ b i y.val

def form (P : (S.next T μ b).Form W) : T.Form W where
  active z := (S.expression T μ b z.1 none).poly P z.2
  retained z := (S.expression T μ b z.1 (some none)).poly P z.2
  maps j := {
    toFun v z := (S.recorded T j).prediction μ b P z.1 v z.2
    map_add' v w := by
      funext z
      exact congrFun (((S.recorded T j).prediction μ b P z.1).map_add v w) z.2
    map_smul' r v := by
      funext z
      exact congrFun (((S.recorded T j).prediction μ b P z.1).map_smul r v) z.2 }

lemma predicted (P : (S.next T μ b).Form W) (i : F.L) (a : T.Tag) :
    T.predicted (S.form T μ b P) i a = (S.expression T μ b i a).poly P := by
  rcases a with _|(_|⟨j,y⟩) <;> rfl

lemma degree (P : (S.next T μ b).Form W)
    (hd : ∀ i z, (P i z).totalDegree ≤ (S.next T μ b).weight i) :
    T.Degree (S.form T μ b P) b.mid := by
  refine ⟨?_,?_,?_⟩
  · intro i hi z
    exact (Nat.le_succ _).trans (Entry.degree hd (S.active T) hi (S.point T) z)
  · intro i _ z
    exact Expansion.degree _ (retained_valid F (S.pool T) μ b i).size hd z
  · intro i hi j v z
    exact Entry.degree hd (S.recorded T j) hi v z

variable {S T μ b} {f : X → F.Z → ℝ}

lemma valid (hs : S.Ready T μ f b) (i : F.L) (a : T.Tag) (ha : T.permitted b.mid i a) :
    (S.expression T μ b i a).Valid (F.weight i) b.count b.raw := by
  rcases a with _|(_|⟨j,y⟩)
  · have hi := ha.resolve_right (by simp)
    exact Entry.valid hs.pool (hs.entries none) hi (S.point_unit T)
  · exact retained_valid _ _ _ _ _
  · have hi := ha.resolve_right (by simp)
    exact Entry.valid hs.pool (hs.entries (some j)) hi y.property

end Source
end LogRank.ScaleTerminal
