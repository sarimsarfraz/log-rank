module
public import LogRank.InverseProduct.Active
public import LogRank.InverseProduct.Endpoint

/-! Coding the endpoint of a public join by the images of its active labels. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Monoid S] [StarMul S] [IsInverse S] [Fintype S]


variable (f : S → Bool) (d : Idem S) {R C B : ℕ}

/-- A dummy input with the required source is available even when
the group for d is trivial. -/
def safe (x : S) := if d ≤ src x then x else d.val

omit [Fintype S] in
lemma safe_eq {x : S} (h : d ≤ src x) : safe d x = x := by simp [safe,h]

omit [Fintype S] in
lemma safe_src (x : S) : d ≤ src (safe d x) := by
  unfold safe
  split
  · assumption
  have he : src d.val = d := by ext; simp
  exact le_of_eq he.symm

variable {f d} {U : Finset (Idem S)}

lemma join_bound (hu : U ⊆ labels f d) : join U ≤ d :=
  join_le fun _ ha => ((mem_labels f).mp (hu ha)).2

def profile (hu : U ⊆ labels f d) (x : S) : U → active f := fun a =>
  ⟨push (safe d x) a.val,
    active_push f _ ((((mem_labels f).mp (hu a.property)).2).trans (safe_src d x))
      ((mem_labels f).mp (hu a.property)).1⟩

lemma same_endpoints (hu : U ⊆ labels f d) {x y : S} (hx : d ≤ src x) (hy : d ≤ src y)
    (h : profile hu x = profile hu y) : push x (join U) = push y (join U) := by
  apply join_map_eq ((join_bound hu).trans hx) ((join_bound hu).trans hy)
  intro a ha
  have he := congrArg Subtype.val (congrFun h ⟨a,ha⟩)
  change push (safe d x) a = push (safe d y) a at he
  rwa [safe_eq d hx,safe_eq d hy] at he

lemma profile_code (hr : (table f).rank ≤ R) (hc : U.card ≤ B) :
    Nonempty ((U → active f) ↪ (Fin (B * Nat.clog 2 (2+R)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,mul_comm B,pow_mul]
  have ha : (active f).card ≤ 2^(Nat.clog 2 (2+R)) :=
    ((card_active f).trans (hr.trans (by omega : R ≤ 2+R))).trans
      (Nat.le_pow_clog (by decide) (2+R))
  exact (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by positivity) hc)

theorem anchor (hr : (table f).rank ≤ R) (hb : PointBudget f C)
    (hu : U ⊆ labels f d) (hm : U.card ≤ B) {c : Idem S} (hc : c ≤ join U) :
    ∃ G, Protocol G (C + B * Nat.clog 2 (2+R) + B * Nat.clog 2 (2+R)) ∧
      ∀ x y, d ≤ src x → d ≤ dst y → G x y = f (x*c.val*y) := by
  obtain ⟨enc⟩ := profile_code hr hm
  let code (x : S) := enc (profile hu x)
  let P s (x : S) := d ≤ src x ∧ code x = s
  let Q t (y : S) := P t (star y)
  have branch s t := endpoint_protocol f hb hc (P s) (Q t)
    (fun _ hx => (join_bound hu).trans hx.1)
    (fun _ hy => (join_bound hu).trans hy.1)
    (fun _ _ hx hy => same_endpoints hu hx.1 hy.1 (enc.injective (hx.2.trans hy.2.symm)))
    (fun _ _ hx hy => same_endpoints hu hx.1 hy.1 (enc.injective (hx.2.trans hy.2.symm)))
  choose G hG h using branch
  refine ⟨_,Protocol.exchange code (fun y => code (star y)) G hG,?_⟩
  intro x y hx hy
  exact h _ _ x y ⟨hx,rfl⟩ ⟨by rw [src_star];exact hy,rfl⟩

end LogRank.InverseProduct
