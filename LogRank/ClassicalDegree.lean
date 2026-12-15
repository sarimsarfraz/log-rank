module
public import LogRank.ClassicalDegreeSpec
public import LogRank.ClassicalDegree.RankOne
public import LogRank.Degree.Listed

/-!
# Deterministic communication from classical composition factors

The two additional families are treated directly in coordinates.
No classification theorem or assertion of exhaustiveness is assumed.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real Subgroup
open scoped Classical Matrix

variable {G S : Type} [Group G] [Group S]

lemma CentralImage.quadratic (h : CentralImage G S) (hg : ClassicalDegree.QuotientOrder G 162) :
    QuadraticDegree S := by
  obtain ⟨p,hp,hk⟩ := h
  exact Degree.of_constant 162 (by norm_num) (fun ι _ _ _ ρ hi hu => hg S ι p hp hk ρ hi hu)

lemma central_cases (hg : ClassicalDegree.QuotientOrder G 162 ∧
    ClassicalDegree.QuotientOrder (_root_.commutator G) 162)
    (h : CentralImage G S ∨ CentralImage (_root_.commutator G) S) : QuadraticDegree S :=
  h.elim (fun h => h.quadratic hg.1) (fun h => h.quadratic hg.2)

lemma OrthogonalFactor.quadratic (h : OrthogonalFactor S) : QuadraticDegree S := by
  obtain ⟨F,_,_,n,t,q,hn,ht,he⟩ := h
  exact central_cases (ClassicalDegree.orthogonal_order (n := Fin n) (t := Fin t)
    (by simpa using hn) (by simpa using ht) q) he

lemma UnitaryFactor.quadratic (h : UnitaryFactor S) : QuadraticDegree S := by
  obtain ⟨F,_,_,n,t,σ,c,h,hs,hσ,hn,ht,he⟩ := h
  by_cases h1 : n = 1
  · subst n
    exact central_cases (ClassicalDegree.unitary_one_order (t := Fin t) hs hσ
      (by simpa using ht) c h) he
  have h₂ : 2 ≤ n := by omega
  have h₃ : t ≤ n := by omega
  exact central_cases (ClassicalDegree.unitary_order (n := Fin n) (t := Fin t)
    (by simpa using h₂) (by simpa using h₃) σ c h) he

lemma ClassicalFactor.quadratic (h : ClassicalFactor S) : QuadraticOrAlt S := by
  rcases h with h|h|h
  · exact Degree.listed h
  · exact Or.inr h.quadratic
  exact Or.inr h.quadratic

theorem classical_two_thirds : ClassicalTwoThirds := by
  intro G _ _ h
  exact quadratic_factor_two_thirds G (fun H hh S _ _ hn p hp => (h H hh S hn p hp).quadratic)

end LogRank
