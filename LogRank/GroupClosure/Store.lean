module
public import LogRank.GroupClosure.Freeze

/-!
# Storing both sides of a new pair identity

A vertex meeting both new sides would be divisible after freezing all its
neighbors. Thus the new sides are unions of vertices. Freeze outside one
side and take the kernel of the other label to store the desired equation.
No irreducibility of a vertex representation on a subgroup is required.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupClosure
open Filter Finset Parent Fusion
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {E : Event X I} {V : Finset (Finset I)} {w : Finset I → Label X I}
  {a b : Label X I} {e f J K : Finset I} {H : Region X}

omit [Fintype I] in
lemma Aligned.union (he : Aligned V e) (hf : Aligned V f) : Aligned V (e ∪ f) := by
  intro v hv
  rcases he _ hv with h|h
  · exact .inl (h.trans subset_union_left)
  rcases hf _ hv with h'|h'
  · exact .inl (h'.trans subset_union_right)
  exact .inr (disjoint_union_right.mpr ⟨h,h'⟩)

omit [Fintype I] in
lemma parts_subset : parts V e ⊆ V :=
  fun _ hv => (mem_parts.mp hv).1

omit [Fintype I] in
lemma parts_mono (h : e ⊆ f) : parts V e ⊆ parts V f := by
  intro v hv
  obtain ⟨hv,hs⟩ := mem_parts.mp hv
  exact mem_parts.mpr ⟨hv,hs.trans h⟩

theorem PairEquation.aligned (h : PairEquation E H a b (parts V (J ∪ K)) w)
    (he : Large E) (hH : Admissible H) (hv : Blocks E V w) (hi : Indivisible E V w)
    (hu : Aligned V (J ∪ K)) (hd : Disjoint J K)
    (ha : OnCoords a J) (hb : OnCoords b K) (sa : Supported E a) (sb : Supported E b) :
    Aligned V J := by
  intro v hV
  by_cases hs : v ⊆ J
  · exact .inl hs
  right
  by_contra hn
  have hsub := (hu v hV).resolve_right (fun h' => hn (disjoint_union_right.mp h').1)
  have hdiv : Division V v (J ∩ v) (K ∩ v) := by
    refine ⟨hV,?_,disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left hd),?_,?_⟩
    · rw [← union_inter_distrib_right,inter_eq_right.mpr hsub]
    · rw [inter_comm]
      exact not_disjoint_iff_nonempty_inter.mp hn
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hs
    exact ⟨j,mem_inter.mpr ⟨(mem_union.mp (hsub hj)).resolve_left hj',hj⟩⟩
  have hs' : {v} ⊆ parts V (J ∪ K) :=
    singleton_subset_iff.mpr (mem_parts.mpr ⟨hV,hsub⟩)
  have hin : ∀ r ∈ ({v} : Finset _), r ⊆ v := fun _ hr => (mem_singleton.mp hr).subset
  have hout : ∀ r ∈ parts V (J ∪ K) \ {v}, Disjoint r v := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    exact hv.disjoint _ (mem_parts.mp hr).1 _ hV (mt mem_singleton.mpr hn)
  obtain ⟨F,y,D,hF,hf,hD,sa',sb',hd'⟩ :=
    h.freeze he hH hv parts_subset sa sb hs' hin hout
  refine hi F D v _ _ _ _ hF hf hD hdiv (ha.fixed _ y) (hb.fixed _ y) sa' sb' ?_
  filter_upwards [hd'] with i hd' x hx s hD
  simpa only [prod_singleton] using (hd' x hx s hD).symm

theorem PairEquation.store (h : PairEquation E H a b (parts V (J ∪ K)) w)
    (he : Large E) (hH : Admissible H) (hv : Blocks E V w) (hj : Aligned V J) (hd : Disjoint J K)
    (ha : OnCoords a J) (hb : OnCoords b K) (sa : Supported E a) (sb : Supported E b) :
    ∃ F D, Large F ∧ Refines F E ∧ Admissible D ∧ Equation F D a (parts V J) w := by
  have hin : ∀ v ∈ parts V J, v ⊆ J := fun _ h => (mem_parts.mp h).2
  have hout : ∀ v ∈ parts V (J ∪ K) \ parts V J, Disjoint v J := by
    intro v h
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    have hv' := (mem_parts.mp h).1
    exact (hj _ hv').resolve_left fun hs => hn (mem_parts.mpr ⟨hv',hs⟩)
  obtain ⟨F,y,D,hF,hf,hD,_,sb',heq⟩ :=
    h.freeze he hH hv parts_subset sa sb (parts_mono subset_union_left) hin hout
  have hk : ∀ᶠ i in U, b i (y i) ∈ (X.atIndex i).S := by
    filter_upwards [hb,sb',hF.eventually_exists] with i hb sb hF
    obtain ⟨x,hx⟩ := hF
    rw [← blend_preserves_right hb hd x]
    exact sb x hx
  refine ⟨F,_,hF,hf,hD.inf (Admissible.kernel (fun i => b i (y i)) hk),?_⟩
  filter_upwards [heq,ha,hb] with i heq ha hb x hx s hs
  have hh := heq x hx s hs.1
  unfold fixed at hh
  rw [blend_preserves_left ha,blend_preserves_right hb hd,
    show X.theta i (b i (y i)) s = 1 from (X.P i).theta_ker hs.2,mul_one] at hh
  exact hh

theorem PairEquation.store_both (h : PairEquation E H a b (parts V (J ∪ K)) w)
    (he : Large E) (hH : Admissible H) (hv : Blocks E V w) (hi : Indivisible E V w)
    (hu : Aligned V (J ∪ K)) (hd : Disjoint J K)
    (ha : OnCoords a J) (hb : OnCoords b K) (sa : Supported E a) (sb : Supported E b) :
    Aligned V J ∧ Aligned V K ∧ ∃ F, Large F ∧ Refines F E ∧
      (∃ D, Admissible D ∧ Equation F D a (parts V J) w) ∧
      (∃ D, Admissible D ∧ Equation F D b (parts V K) w) := by
  have h' : PairEquation E H b a (parts V (K ∪ J)) w := by rw [union_comm]; exact h.flip
  have hu' : Aligned V (K ∪ J) := by rw [union_comm]; exact hu
  have hj := h.aligned he hH hv hi hu hd ha hb sa sb
  have hk := h'.aligned he hH hv hi hu' hd.symm hb ha sb sa
  obtain ⟨F,D,hF,hf,hD,h₁⟩ := h.store he hH hv hj hd ha hb sa sb
  obtain ⟨F',D',hF',hf',hD',h₂⟩ := (h'.shrink hf).store hF hH (hv.shrink hf) hk hd.symm hb ha
    (sb.shrink hf) (sa.shrink hf)
  exact ⟨hj,hk,F',hF',hf'.trans hf,⟨D,hD,h₁.shrink hf'⟩,D',hD',h₂⟩

end LogRank.GroupClosure
