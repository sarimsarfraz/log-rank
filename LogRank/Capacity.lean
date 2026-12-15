module

public import LogRank.CapacitySpec
public import LogRank.Entropy
public import LogRank.Parent

/-!
# Capacity and replication of certificates

First use the entropy estimate with an arbitrary error tolerance. A
certificate then induces a normalized coupling on its visible and auxiliary
coordinates. The parent bound gives a predictor; independent auxiliary
coordinates can be fixed by averaging. Replicating the visible coordinates
independently preserves the statement in each row.
-/

@[expose] public section
noncomputable section

namespace LogRank

open Finset Real
open scoped Classical

/-- Lists with an arbitrary fixed miss probability. -/
theorem broad_theorem : BroadTheorem := by
  intro d hd n hn ε hε
  let B := Entropy.Law.budget (8*d)
  let H := (B : ℝ) * log (2 * (n:ℝ))
  have hH : 0 < H := mul_pos (by exact_mod_cast Entropy.Law.budget_pos (8*d))
    (Entropy.Law.log_double_pos hn)
  obtain ⟨R,hR⟩ := exists_nat_gt (exp (H/ε))
  have hr : 0 < (R:ℝ) := (exp_pos _).trans hR
  have hlog := log_lt_log (exp_pos _) hR
  rw [log_exp] at hlog
  have hl : 0 < log (R:ℝ) := (div_pos hH hε).trans hlog
  refine ⟨Entropy.threshold d 1,R,by exact_mod_cast hr,?_⟩
  intro K hK A _ _ p S hp hs hc hnf I _ _ hI i
  let P : Entropy.Law A := ⟨p,hp.1,hp.2⟩
  have he := Entropy.summand_entropy hd le_rfl hK p S hs hc hnf P
    (fun x => by simp [P]) n hn
  have hu : P.H + (P.walk (n-1)).H - (P.conv (P.walk (n-1))).H ≤ log (R:ℝ) * ε := by
    have hb : P.loss (n-1) ≤ H := (P.loss_mono (Nat.sub_le n 1)).trans he
    rw [Entropy.Law.loss,Entropy.Law.gain,Entropy.Law.walk_succ] at hb
    linarith [(div_lt_iff₀ hε).mp hlog]
  obtain ⟨L,hL,hfail⟩ := P.list_post (P.walk (n-1)) R hr hl hu
  refine ⟨L,hL,?_⟩
  rw [← P.iid_joint n I hI i (fun a z => if a ∈ L z then 0 else 1)] at hfail
  simpa only [mul_ite,mul_zero,mul_one] using hfail

namespace Capacity

open Parent
variable {A I U : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

private lemma split_sum (f : (I ⊕ U → A) → ℝ) :
    ∑ z, f z = ∑ x : I → A, ∑ u : U → A, f (Sum.elim x u) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I U A).symm f,Fintype.sum_prod_type]
  rfl

omit [Fintype A] [DecidableEq I] [DecidableEq U] in
private lemma iid_split (p : A → ℝ) (x : I → A) (u : U → A) :
    iid p (Sum.elim x u) = iid p x * iid p u := by
  rw [iid,Fintype.prod_sum_type]
  rfl

/-- A score calculated on an independently padded tuple is the mean of the
scores with the padding fixed. -/
private lemma mass_split (p : A → ℝ) (E : (I ⊕ U → A) → Prop) :
    mass p E = avg (iid (I := U) p)
      (fun u => mass p (fun x : I → A => E (Sum.elim x u))) := by
  rw [mass,split_sum,sum_comm]
  simp only [avg,mass,mul_sum,mul_ite,mul_zero,iid_split]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm]

variable (p : A → ℝ) (ok : (I → A) → (U → A) → Prop)
    (Y : (I → A) → (U → A) → (I ⊕ U → A))

/-- Joint weight restricted to successful completions. -/
private def raw (z y : I ⊕ U → A) : ℝ :=
  if ok (z ∘ Sum.inl) (z ∘ Sum.inr) ∧ Y (z ∘ Sum.inl) (z ∘ Sum.inr) = y
  then iid p z else 0

omit [Fintype A] [DecidableEq I] [DecidableEq U] in
private lemma raw_nn (hp : ∀ a, 0 ≤ p a) (z y : I ⊕ U → A) :
    0 ≤ raw p ok Y z y := by
  unfold raw
  split
  · exact iid_nonneg hp z
  exact le_rfl

private lemma raw_left (z : I ⊕ U → A) :
    ∑ y, raw p ok Y z y = if ok (z ∘ Sum.inl) (z ∘ Sum.inr) then iid p z else 0 := by
  by_cases h : ok (z ∘ Sum.inl) (z ∘ Sum.inr) <;> simp [raw,h]

private lemma raw_right (y : I ⊕ U → A) :
    ∑ z, raw p ok Y z y =
    ∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0 := by
  rw [split_sum]
  simp only [raw,iid_split]
  rfl

private def total : ℝ := ∑ z, ∑ y, raw p ok Y z y

private lemma total_lower (hp : IsLaw p) {C c : ℝ} (hC : 0 < C)
    {E : (I → A) → Prop} (hm : c ≤ mass p E)
    (hok : ∀ x, E x → 1 ≤ C * ∑ u, if ok x u then iid p u else 0) :
    c / C ≤ total p ok Y := by
  apply (div_le_iff₀ hC).mpr
  refine hm.trans ?_
  rw [mass,total,split_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  simp only [raw_left,iid_split]
  change (if E x then iid p x else 0) ≤
    (∑ u, if ok x u then iid p x * iid p u else 0) * C
  simp only [← mul_ite_zero,← mul_sum]
  by_cases h : E x
  · rw [ite_eq_left h]
    have h' := mul_le_mul_of_nonneg_left (hok x h) (iid_nonneg hp.1 x)
    linarith
  rw [ite_eq_right h]
  exact mul_nonneg (mul_nonneg (iid_nonneg hp.1 x) (sum_nonneg fun u _ => by
    split <;> [exact iid_nonneg hp.1 _; exact le_rfl])) hC.le


omit [Fintype A] [DecidableEq I] [DecidableEq U] in
private lemma raw_ok (z y : I ⊕ U → A) (h : raw p ok Y z y ≠ 0) :
    ok (z ∘ Sum.inl) (z ∘ Sum.inr) ∧ Y (z ∘ Sum.inl) (z ∘ Sum.inr) = y := by
  by_contra h'
  simp [raw,h'] at h

private lemma raw_predict (hp : IsLaw p)
    (E : (I → A) → Prop) (g : (I → A) → A) (i₀ : I ⊕ U)
    (hout : ∀ x u, ok x u → E x ∧ Y x u i₀ = g x)
    (h : (I ⊕ U → A) → A) :
    (∑ z, ∑ y, if h z = y i₀ then raw p ok Y z y else 0) ≤
    mass p (fun z => E (z ∘ Sum.inl) ∧ g (z ∘ Sum.inl) = h z) := by
  unfold mass
  refine sum_le_sum fun z _ => ?_
  by_cases hz : E (z ∘ Sum.inl) ∧ g (z ∘ Sum.inl) = h z
  · rw [ite_eq_left hz]
    refine le_trans (b := ∑ y, raw p ok Y z y) (sum_le_sum fun y _ => ?_) ?_
    · split
      · exact le_rfl
      exact raw_nn p ok Y hp.1 _ _
    rw [raw_left]
    split
    · exact le_rfl
    exact iid_nonneg hp.1 z
  rw [ite_eq_right hz]
  apply sum_nonpos
  intro y _
  split
  · rename_i he
    by_cases hn : raw p ok Y z y = 0
    · exact hn.le
    obtain ⟨hok,hY⟩ := raw_ok p ok Y z y hn
    obtain ⟨hE,hg⟩ := hout _ _ hok
    rw [hY] at hg
    exact (hz ⟨hE,hg.symm.trans he.symm⟩).elim
  exact le_rfl

private lemma normalize_le {a b C L Z : ℝ} (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hL : 0 < L) (hZ : L ≤ Z) (ha : a ≤ C * b) :
    a / Z ≤ C / L * b := by
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hC hb) ha hL hZ

/-- A predictor omitting an original input remains independent of it
when the auxiliary tuple is fixed. -/
private lemma fix_aux (hp : IsLaw p) (E : (I → A) → Prop) (g : (I → A) → A)
    {j : I} {η : ℝ} (hbad : ∀ f, Uses (univ.erase j) f →
      mass p (fun x => E x ∧ g x = f x) < η)
    (h : (I ⊕ U → A) → A)
    (hh : ∀ z z', (∀ i, i ≠ Sum.inl j → z i = z' i) → h z = h z') :
    mass p (fun z => E (z ∘ Sum.inl) ∧ g (z ∘ Sum.inl) = h z) ≤ η := by
  rw [mass_split]
  have hl := law_iid (I := U) hp
  refine le_trans (avg_mono hl (g := fun _ => η) fun u => ?_) (avg_const hl η).le
  refine (hbad (fun x => h (Sum.elim x u)) ?_).le
  intro x y hxy
  apply hh
  rintro (i|i) hi
  · exact hxy i (mem_erase.mpr ⟨fun e => hi (congrArg Sum.inl e),mem_univ _⟩)
  rfl
end Capacity

open Capacity Parent

/-- Any certificate charging an event of mass c admits a predictor missing
one of any more than D specified coordinates. -/
theorem capacity_theorem : CapacityTheorem := by
  intro d hd
  obtain ⟨D,hD⟩ := list_theorem d hd
  refine ⟨D,?_⟩
  intro n m hn C c hC hc hc'
  let L := c / C
  have hC' : 0 < C := by linarith
  have hL : 0 < L := div_pos hc hC'
  have hM : 1 ≤ C / L := (one_le_div hL).mpr
    (((div_le_one hC').mpr (hc'.trans hC)).trans hC)
  obtain ⟨N,hN,δ,hδ,hparent⟩ := parent_theorem D (n+m) (C/L) (by omega) hM
  obtain ⟨K₀,hK₀⟩ := hD _ hM N hN
  refine ⟨K₀,δ*L,mul_pos hδ hL,?_⟩
  intro K hK A I _ _ _ _ hi p S hp hs hcard hnf E g J hm hcert hJ
  obtain ⟨i₀,ok,Y,hout,hok,hY⟩ := hcert
  let Z := total p ok Y
  have hZ : L ≤ Z := total_lower p ok Y hp hC' hm hok
  have hZ' := hL.trans_le hZ
  let μ := fun z y => raw p ok Y z y / Z
  have hco (z y) (h : μ z y ≠ 0) :
      E (z ∘ Sum.inl) ∧ y i₀ = g (z ∘ Sum.inl) ∧ ∑ j, z j = ∑ j, y j := by
    obtain ⟨ho,he⟩ := raw_ok p ok Y z y (div_ne_zero_iff.mp h).1
    obtain ⟨hE,hg,hS⟩ := hout _ _ ho
    rw [he] at hg hS
    exact ⟨hE,hg,by rw [Fintype.sum_sum_type z]; exact hS.symm⟩
  have hsize : Fintype.card (I ⊕ Fin m) = n+m := by
    rw [Fintype.card_sum,hi,Fintype.card_fin]
  have hlists := hK₀ K hK A p S hp hs hcard hnf
  by_contra! hbad
  apply hJ.not_ge
  rw [← card_map (Function.Embedding.inl (β := Fin m)) (s := J)]
  refine hparent A (I ⊕ Fin m) hsize p hp hlists μ
    (fun z y => div_nonneg (raw_nn p ok Y hp.1 z y) hZ'.le) ?_ ?_ ?_
    (fun z y h => (hco z y h).2.2) i₀ (fun z => g (z ∘ Sum.inl)) _
    (fun z y h => (hco z y h).2.1.symm) ?_
  · simp only [μ,← sum_div]
    exact div_self hZ'.ne'
  · intro z
    simp only [μ,← sum_div]
    refine normalize_le (iid_nonneg hp.1 _) hC'.le hL hZ ?_
    rw [raw_left]
    split
    · exact le_mul_of_one_le_left (iid_nonneg hp.1 _) hC
    exact mul_nonneg hC'.le (iid_nonneg hp.1 _)
  · intro y
    simp only [μ,← sum_div]
    refine normalize_le (iid_nonneg hp.1 _) hC'.le hL hZ ?_
    rw [raw_right]
    exact hY y
  · intro j' hj' h hh
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hj'
    have hfix := fix_aux p hp E g (hbad j hj) h hh
    have hpred := raw_predict p ok Y hp E g i₀
      (fun x u ho => ⟨(hout x u ho).1,(hout x u ho).2.1⟩) h
    have hle := (hpred.trans hfix).trans (mul_le_mul_of_nonneg_left hZ hδ.le)
    have hnorm := (div_le_iff₀ hZ').mpr hle
    simpa only [sum_div,ite_div,zero_div] using hnorm


namespace Replicas

variable {R I A U : Type} [DecidableEq R] (r : R)

private def row (z : R × I → A) : I → A := fun i => z (r,i)

private def rest (z : R × I → A) : {s // s ≠ r} → I → A :=
  fun s i => z (s.1,i)

private def pack (x : I → A) (v : {s // s ≠ r} → I → A) : R × I → A :=
  fun z => if h : z.1 = r then x z.2 else v ⟨z.1,h⟩ z.2

@[simp] private lemma row_pack (x : I → A) (v : {s // s ≠ r} → I → A) :
    row r (pack r x v) = x := by
  ext i
  simp [row,pack]

@[simp] private lemma rest_pack (x : I → A) (v : {s // s ≠ r} → I → A) :
    rest r (pack r x v) = v := by
  ext s i
  simp [rest,pack,s.property]

@[simp] private lemma pack_row_rest (z : R × I → A) :
    pack r (row r z) (rest r z) = z := by
  funext ⟨s,i⟩
  by_cases hs : s = r <;> simp [pack,row,rest,hs]

private def packEquiv :
    (({s // s ≠ r} → I → A) × (I → A)) ≃ (R × I → A) where
  toFun z := pack r z.2 z.1
  invFun z := (rest r z,row r z)
  left_inv z := by simp
  right_inv z := pack_row_rest r z

/-- Embed an output coordinate in the designated row, leaving the
auxiliary coordinates unchanged. -/
private def tag : I ⊕ U → R × I ⊕ U := Sum.map (fun i => (r,i)) id

private def stretch (v : {s // s ≠ r} → I → A) (y : I ⊕ U → A) : R × I ⊕ U → A :=
  Sum.elim (pack r (y ∘ Sum.inl) v) (y ∘ Sum.inr)

@[simp] private lemma stretch_tag (v : {s // s ≠ r} → I → A) (y : I ⊕ U → A)
    (i : I ⊕ U) : stretch r v y (tag r i) = y i := by
  cases i <;> simp [stretch,tag,pack]

private lemma stretch_surj (z : R × I ⊕ U → A) :
    ∃ v y, stretch r v y = z := by
  refine ⟨rest r (z ∘ Sum.inl),z ∘ tag r,?_⟩
  funext j
  rcases j with ⟨s,i⟩|u
  · by_cases hs : s = r <;> simp [stretch,tag,pack,rest,hs]
  rfl

private lemma stretch_eq (v v' : {s // s ≠ r} → I → A) (y y' : I ⊕ U → A) :
    stretch r v y = stretch r v' y' ↔ v = v' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · have he := congrArg (fun z => rest r (z ∘ Sum.inl)) h
      change rest r (pack r (y ∘ Sum.inl) v) = rest r (pack r (y' ∘ Sum.inl) v') at he
      simpa using he
    funext i
    simpa using congrFun h (tag r i)
  rintro ⟨rfl,rfl⟩
  rfl

variable [Fintype R] [Fintype I] [Fintype U]

private lemma weight_pack (p : A → ℝ) (x : I → A) (v : {s // s ≠ r} → I → A) :
    iid p (pack r x v) = iid p x * iid (iid p) v := by
  have hh (z : R × I → A) : iid p z = iid p (row r z) * iid (iid p) (rest r z) := by
    rw [iid,Fintype.prod_prod_type,Fintype.prod_eq_mul_prod_subtype_ne _ r]
    rfl
  rw [hh,row_pack,rest_pack]

private lemma weight_stretch (p : A → ℝ) (v : {s // s ≠ r} → I → A) (y : I ⊕ U → A) :
    iid p (stretch r v y) = iid p y * iid (iid p) v := by
  rw [stretch,iid_split,weight_pack]
  have he : iid p y = iid p (y ∘ Sum.inl) * iid p (y ∘ Sum.inr) := by
    rw [iid,Fintype.prod_sum_type]
    rfl
  rw [he]
  ring

private lemma sum_rows [Fintype A] [DecidableEq I] (f : (R × I → A) → ℝ) :
    ∑ z, f z = ∑ v, ∑ x, f (pack r x v) := by
  rw [← Equiv.sum_comp (packEquiv r) f,Fintype.sum_prod_type]
  rfl

private lemma sum_row [AddCommGroup A] (z : R × I → A) :
    ∑ j, z j = (∑ i, row r z i) + ∑ s, ∑ i, rest r z s i := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_add_sum_subtype_ne _ r]
  rfl

private lemma sum_stretch [AddCommGroup A] (v : {s // s ≠ r} → I → A) (y : I ⊕ U → A) :
    (∑ j, stretch r v y j) = (∑ i, y i) + ∑ s, ∑ i, v s i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type y]
  simp only [stretch,Sum.elim_inl,Sum.elim_inr]
  rw [sum_row r,row_pack,rest_pack,add_right_comm]
  rfl

private lemma mass_all [Fintype A] [DecidableEq I] (p : A → ℝ) (E : (I → A) → Prop) :
    mass p (fun z : R × I → A => ∀ s, E (row s z)) = (mass p E) ^ Fintype.card R := by
  calc
    _ = ∑ t : R → I → A, ∏ s, if E (t s) then iid p (t s) else 0 := by
      refine Fintype.sum_equiv (Equiv.curry R I A) _ _ fun z => ?_
      simp only [prod_ite_zero,mem_univ,forall_const,iid,Fintype.prod_prod_type]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : R) (x : I → A) => if E x then iid p x else 0)]
      simp [mass]


variable [Fintype A] [DecidableEq I]

/-- A successful transformation in one row, extended by the identity elsewhere,
has the same output density bound. -/
private lemma extend_output [DecidableEq U] (p : A → ℝ) (hp : IsLaw p)
    (F : (R × I → A) → Prop)
    (ok : (I → A) → (U → A) → Prop) (Y : (I → A) → (U → A) → (I ⊕ U → A))
    {C : ℝ}
    (hY : ∀ y, (∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0)
      ≤ C * iid p y) (z : R × I ⊕ U → A) :
    (∑ t, ∑ u, if (F t ∧ ok (row r t) u) ∧
        stretch r (rest r t) (Y (row r t) u) = z then iid p t * iid p u else 0)
      ≤ C * iid p z := by
  obtain ⟨v,y,rfl⟩ := stretch_surj r z
  rw [sum_rows r,weight_stretch]
  simp only [row_pack,rest_pack,stretch_eq,weight_pack]
  calc
    _ ≤ ∑ w, if w = v then
        iid (iid p) v * (∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0)
        else 0 := by
      refine sum_le_sum fun w _ => ?_
      by_cases hw : w = v
      · subst w
        rw [ite_eq_left rfl]
        simp only [mul_sum]
        refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
        split
        · rename_i h
          rw [ite_eq_left ⟨h.1.2,h.2.2⟩]
          exact le_of_eq (by ring)
        split
        · exact mul_nonneg (iid_nonneg (iid_nonneg hp.1) _)
            (mul_nonneg (iid_nonneg hp.1 _) (iid_nonneg hp.1 _))
        rw [mul_zero]
      simp [hw]
    _ = iid (iid p) v * (∑ x, ∑ u, if ok x u ∧ Y x u = y then iid p x * iid p u else 0)
      := by simp
    _ ≤ _ := by
      rw [mul_comm (iid p y),mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hY y) (iid_nonneg (iid_nonneg hp.1) _)

private lemma extend_cert [AddCommGroup A] (p : A → ℝ) (hp : IsLaw p)
    (E : (I → A) → Prop) (g : (I → A) → A) {m : ℕ} {C : ℝ}
    (hcert : Cert p E g m C) (F : (R × I → A) → Prop)
    (hF : ∀ t, F t → E (row r t)) :
    Cert p F (fun t => g (row r t)) m C := by
  obtain ⟨i₀,ok,Y,hout,hok,hY⟩ := hcert
  refine ⟨tag r i₀,fun t u => F t ∧ ok (row r t) u,
    fun t u => stretch r (rest r t) (Y (row r t) u),?_,?_,?_⟩
  · intro t u ht
    obtain ⟨_,hg,hs⟩ := hout _ _ ht.2
    dsimp only
    refine ⟨ht.1,?_,?_⟩
    · rw [stretch_tag,hg]
    rw [sum_stretch,hs,sum_row r t,add_right_comm]
  · intro t ht
    simpa only [ht,true_and] using hok _ (hF t ht)
  · intro y
    refine le_trans (le_of_eq ?_) (extend_output r p hp F ok Y hY y)
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      ite_congr rfl (fun _ => rfl) (fun _ => rfl)


/-- Auxiliary rows are independent under the input reference law, so
one fixed choice is at least as successful as their average. -/
private lemma fix_rows [Nonempty A] (p : A → ℝ) (hp : IsLaw p)
    (E : (I → A) → Prop) (g : (I → A) → A)
    (F : (R × I → A) → Prop) (hF : ∀ t, F t → E (row r t))
    (j : I) (h : (R × I → A) → A) (hh : Uses (univ.erase (r,j)) h) :
    ∃ h' : (I → A) → A, Uses (univ.erase j) h' ∧
      mass p (fun t => F t ∧ g (row r t) = h t) ≤
      mass p (fun x => E x ∧ g x = h' x) := by
  let score := fun v => mass p (fun x => E x ∧ g x = h (pack r x v))
  obtain ⟨w,_,hw⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨fun x => h (pack r x w),?_,?_⟩
  · intro x y hxy
    apply hh
    rintro ⟨s,i⟩ hi
    by_cases hs : s = r
    · subst s
      have hij : i ≠ j := fun e => (mem_erase.mp hi).1 (by rw [e])
      simpa [pack] using hxy i (mem_erase.mpr ⟨hij,mem_univ _⟩)
    simp [pack,hs]
  have hl : IsLaw (iid (I := {s // s ≠ r}) (iid (I := I) p)) := law_iid (law_iid hp)
  calc
    _ ≤ avg (iid (iid p)) score := by
      rw [mass,sum_rows r]
      simp only [avg,score,mass,mul_sum,mul_ite,mul_zero,weight_pack,row_pack]
      refine sum_le_sum fun v _ => sum_le_sum fun x _ => ?_
      by_cases hx : F (pack r x v) ∧ g x = h (pack r x v)
      · have he := hF _ hx.1
        rw [row_pack] at he
        rw [ite_eq_left hx,ite_eq_left ⟨he,hx.2⟩,mul_comm]
      rw [ite_eq_right hx]
      split
      · exact mul_nonneg (iid_nonneg (iid_nonneg hp.1) _) (iid_nonneg hp.1 _)
      exact le_rfl
    _ ≤ score w := (avg_mono hl (g := fun _ => score w)
      (fun v => hw v (mem_univ _))).trans_eq (avg_const hl _)

end Replicas


/-- Independent copies on a common event. No extra auxiliary inputs are needed. -/
theorem replication_theorem : ReplicationTheorem := by
  intro A I _ _ _ _ p N E g m C hp _ hcert
  let F := fun z : Fin N × I → A => ∀ r, E (Replicas.row r z)
  refine ⟨?_,?_⟩
  · exact (Replicas.mass_all (R := Fin N) p E).trans (by rw [Fintype.card_fin])
  intro r
  have hF : ∀ z, F z → E (Replicas.row r z) := fun _ h => h r
  exact ⟨Replicas.extend_cert r p hp E g hcert F hF,Replicas.fix_rows r p hp E g F hF⟩

end LogRank
