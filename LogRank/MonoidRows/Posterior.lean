module
public import LogRank.MonoidRows.Rows

/-!
# Exact posterior formulas for the two-row experiment

All conditioning statements are evaluated on positive-probability
inputs. Summing out one or two coordinates gives the final walk,
with no hypotheses on parity, periodicity, or support size.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] (η : Law G)
    [Fintype I] [DecidableEq I]

omit [AddCommMonoid G] in
theorem E_update (i : I) (f : (I → G) → ℝ) :
    (η.samples I).E (fun x => η.E fun z => f (Function.update x i z)) =
      (η.samples I).E f :=
  (E_tensor_update (fun _ : I => η) i f).symm

omit [Fintype G] in
theorem rest_add (x : I → G) (i : I) : rest x i + x i = ∑ j, x j :=
  sum_erase_add _ _ (mem_univ i)

omit [Fintype G] in
theorem add_rest (x : I → G) (i : I) : x i + rest x i = ∑ j, x j := by
  rw [add_comm,rest_add]

theorem E_one_rest (i : I) (f : G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (rest x i)) =
    η.E (fun a => (MonoidHeat.walk η (Fintype.card I - 1)).E (fun t => f a t)) := by
  let J := {j // j ≠ i}
  have hJ : Fintype.card J = Fintype.card I - 1 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq]
  rw [← hJ,← tensor_const,E_tensor_split _ i]
  refine η.E_congr fun a _ => ?_
  rw [← MonoidHeat.E_samples_sum (I := J)]
  refine (η.samples J).E_congr fun y _ => ?_
  simp only [Equiv.piSplitAt_symm_apply,rest]
  congr 1
  rw [sum_subtype (univ.erase i) (by simp : ∀ j, j ∈ univ.erase i ↔ j ≠ i)]
  exact
      (sum_congr rfl fun j _ => by simp only [dite_eq_right j.property])

theorem E_one_sum (i : I) (f : G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (∑ j, x j)) =
    η.E (fun a => (MonoidHeat.walk η (Fintype.card I - 1)).E (fun t => f a (a+t))) := by
  simpa only [add_rest] using E_one_rest η i (fun a t => f a (a+t))

theorem E_two_sum {i j : I} (h : i ≠ j) (f : G → G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (x j) (∑ k, x k)) =
    η.E (fun a => η.E fun c => (MonoidHeat.walk η (Fintype.card I - 2)).E fun t => f a c (a+(c+t))) := by
  let J := {k // k ≠ i}
  let v : J := ⟨j,h.symm⟩
  have hJ : Fintype.card J - 1 = Fintype.card I - 2 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun k => k = i),Fintype.card_subtype_eq]
    omega
  rw [← hJ,← tensor_const,E_tensor_split _ i]
  refine η.E_congr fun a _ => ?_
  rw [← E_one_sum η v (fun c t => f a c (a+t))]
  refine (η.samples J).E_congr fun y _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply,dite_eq_right h.symm]
  congr 2
  exact sum_congr rfl fun k _ => by simp only [dite_eq_right k.property]

theorem E_two {i j : I} (h : i ≠ j) (f : G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (x j)) = η.E (fun a => η.E (f a)) := by
  simpa using E_two_sum η h (fun a c _ => f a c)

theorem E_swap (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E (fun t => f (t.2,t.1)) = (draw η I).E f := by
  rw [E_draw,E_draw]
  exact Heat.E_swap _ _ (fun x y => f (y,x))

theorem E_perm (e : Equiv.Perm I) (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E (fun t => f (t.1,t.2 ∘ e)) = (draw η I).E f := by
  rw [E_draw,E_draw]
  refine (η.samples I).E_congr fun x hx =>
    Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl G)) _ _ fun y => ?_
  simp only [Equiv.arrowCongr_apply,Equiv.symm_symm,Equiv.refl_apply,
    posterior_apply _ _ hx,samples_apply,Function.comp_apply]
  rw [Equiv.sum_comp e y,Equiv.prod_comp e (fun i => η (y i))]
  rfl

theorem posterior_push {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    (μ : Law Ω) (S : Ω → A) (Z : Ω → B) {x : Ω} (hx : 0 < μ x) (b : B) :
    (posterior μ S x).push Z b =
      μ.E (fun y => if S y = S x then (if Z y = b then 1 else 0) else 0) / μ.push S (S x) := by
  rw [push_apply,posterior,E_condition _ _ (fiber_pos μ S hx),push_eq_prob]

theorem p_given_sum (i : I) {x : I → G} (hx : 0 < η.samples I x) (a : G) :
    (posterior (η.samples I) (fun y => ∑ j, y j) x).push (fun y => y i) a =
      p η (Fintype.card I) (∑ j, x j) a := by
  let q := ∑ j, x j
  rw [posterior_push _ _ _ hx,MonoidHeat.push_samples_sum,p]
  congr 1
  rw [E_one_sum η i (fun z t => if t = q then (if z = a then 1 else 0) else 0)]
  rw [E,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [ite_true,prob_E]
    rfl
  intro z _ hz
  simp [hz]

theorem b_given_sum {i j : I} (h : i ≠ j) {x : I → G} (hx : 0 < η.samples I x) (a c : G) :
    (posterior (η.samples I) (fun y => ∑ k, y k) x).push (fun y => (y i,y j)) (a,c) =
      b η (Fintype.card I) (∑ k, x k) a c := by
  let q := ∑ k, x k
  rw [posterior_push _ _ _ hx,MonoidHeat.push_samples_sum,b]
  congr 1
  simp only [Prod.mk.injEq,ite_and]
  rw [E_two_sum η h (fun z u t => if t = q then (if z = a then if u = c then 1 else 0 else 0) else 0)]
  rw [E,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [ite_true]
    rw [E,sum_eq_single_of_mem c (mem_univ _)]
    · simp only [ite_true,prob_E,mul_assoc]
      rfl
    intro z _ hz
    simp [hz]
  intro z _ hz
  simp [hz]

theorem E_p (j : I) (f : (I → G) → G → ℝ) :
    (draw η I).E (fun t => f t.1 (t.2 j)) =
    (η.samples I).E (fun x => ∑ a, p η (Fintype.card I) (∑ i, x i) a * f x a) := by
  rw [E_draw]
  refine (η.samples I).E_congr fun x hx => ?_
  rw [← E_push _ (fun y : I → G => y j) (f x),E]
  exact sum_congr rfl fun a _ => by rw [p_given_sum η j hx a]

theorem E_b {j k : I} (h : j ≠ k) (f : (I → G) → G → G → ℝ) :
    (draw η I).E (fun t => f t.1 (t.2 j) (t.2 k)) =
    (η.samples I).E (fun x => ∑ a, ∑ c, b η (Fintype.card I) (∑ i, x i) a c * f x a c) := by
  rw [E_draw]
  refine (η.samples I).E_congr fun x hx => ?_
  rw [← E_push _ (fun y : I → G => (y j,y k)) (fun y => f x y.1 y.2),E,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_given_sum η h hx a c]

theorem E_left (f : (I → G) → ℝ) :
    (draw η I).E (fun t => f t.1) = (η.samples I).E f := by
  rw [← E_push _ Prod.fst f,(coupling η I).left]

theorem E_right (f : (I → G) → ℝ) :
    (draw η I).E (fun t => f t.2) = (η.samples I).E f := by
  rw [← E_push _ Prod.snd f,(coupling η I).right]

/-- To identify the conditional law, it suffices to reproduce every
expectation of a statistic of the observation and the output label. -/
theorem posterior_unique {Ω A B : Type} [Fintype Ω] [Fintype A]
    (μ : Law Ω) (S : Ω → B) (Z : Ω → A) (g : Ω → A → ℝ)
    (hg : ∀ x y, S x = S y → g x = g y)
    (h : ∀ f : B → A → ℝ, μ.E (fun t => f (S t) (Z t)) =
      μ.E (fun t => ∑ a, g t a * f (S t) a))
    {x : Ω} (hx : 0 < μ x) (a : A) :
    (posterior μ S x).push Z a = g x a := by
  rw [push_apply,posterior,E_condition _ _ (fiber_pos μ S hx),
      div_eq_iff (fiber_pos μ S hx).ne',prob_E,← E_mul_left]
  rw [h (fun s z => if s = S x then (if z = a then 1 else 0) else 0)]
  refine μ.E_congr fun y _ => ?_
  by_cases hy : S y = S x
  · simp only [hg y x hy,hy,ite_true,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ]
  simp [hy]

theorem p_given_obs {B : Type} (S : (I → G) → B) (hS : ∀ x y, S x = S y →
    ∑ i, x i = ∑ i, y i) (j : I)
    {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (fun u => S u.1) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a := by
  refine posterior_unique _ _ _ (fun u => p η (Fintype.card I) (∑ i, u.1 i))
    (fun x y h => by rw [hS x.1 y.1 h]) ?_ ht a
  intro f
  rw [E_p η j (fun x => f (S x)),← E_left η]

theorem p_given_total (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (fun u => ∑ i, u.1 i) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η (fun x => ∑ i, x i) (fun _ _ h => h) j ht a

theorem p_given_left (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) Prod.fst t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η id (fun x y h => by change x = y at h; rw [h]) j ht a

theorem p_given_view (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (view Prod.fst univ) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η (view id univ)
    (fun _ _ h => sum_congr rfl fun i hi => congrFun h ⟨i,hi⟩) j ht a

omit [Fintype G] in
theorem sum_update (x : I → G) (i : I) (z : G) :
    ∑ j, Function.update x i z j = rest x i + z := by
  rw [← sum_erase_add _ _ (mem_univ i),Function.update_self,rest]
  exact congrArg (· + z) (sum_congr rfl fun j hj =>
    Function.update_of_ne (mem_erase.mp hj).1 _ _)

theorem E_F (i j : I) (f : ((univ.erase i) → G) → G → ℝ) :
    (draw η I).E (fun t => f (view Prod.fst (univ.erase i) t) (t.2 j)) =
    (η.samples I).E (fun x => ∑ a,
      F η (Fintype.card I) (rest x i) a * f (view id (univ.erase i) x) a) := by
  let V : (I → G) → _ := view id (univ.erase i)
  let g (x : I → G) := ∑ a, p η (Fintype.card I) (∑ k, x k) a * f (V x) a
  have hV (x : I → G) (z : G) : V (Function.update x i z) = V x :=
    funext fun j => Function.update_of_ne (mem_erase.mp j.property).1 _ _
  change (draw η I).E (fun t => f (V t.1) (t.2 j)) = _
  rw [E_p η j (fun x => f (V x)),← E_update η i g]
  refine (η.samples I).E_congr fun x _ => ?_
  simp only [g,sum_update,hV,E_sum,E_mul_right,F,V]

theorem F_given_erase (i j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (view Prod.fst (univ.erase i)) t).push (fun u => u.2 j) a =
      F η (Fintype.card I) (rest t.1 i) a := by
  refine posterior_unique (draw η I) (view Prod.fst (univ.erase i)) (fun u => u.2 j)
    (fun u => F η (Fintype.card I) (rest u.1 i))
    ?_ ?_ ht a
  · intro x y h
    unfold rest
    exact congrArg (F η _) (sum_congr rfl fun k hk => congrFun h ⟨k,hk⟩)
  intro f
  rw [E_F η i j f,← E_left η]
  rfl

end LogRank.MonoidRows
