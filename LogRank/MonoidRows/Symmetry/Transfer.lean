module
public import LogRank.MonoidRows.Tight

/-!
# The posterior comparison with a noncancellative sum

The two independent completions have complementary sums v and w.
After decoding the common output a on both sides of the enlarged
total, we have v+z = w+x. Only three upper estimates need to be
tight. All lower estimates simply use the actual complementary term.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Symmetry
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) {K L : ℝ} {n d D : ℕ}

def term (n : ℕ) (q a u : G) :=
  η a * MonoidHeat.walk η (n-1) u / MonoidHeat.walk η n q

lemma term_nn (n : ℕ) (q a u : G) : 0 ≤ term η n q a u :=
  div_nonneg (mul_nonneg (η.nn _) (Law.nn _ _)) (Law.nn _ _)

lemma lower {a q u : G} (h : a+u = q) : term η n q a u ≤ p η n q a :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Law.prob_ge _ _ h) (η.nn a)) (Law.nn _ _)

lemma upper {a q u : G} (h : a+u = q) (ht : Tight η n a u) :
    p η n q a ≤ 2 * term η n q a u := by
  subst q
  unfold term p
  rw [← mul_div_assoc,mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (η.nn a)) (Law.nn _ _)

lemma transpose (hn : 1 ≤ n) {u v w x a z : G}
    (hq : u+x = a+v) (hq' : u+z = a+w) (hs : v+z = w+x)
    (hx : Tight η n x u) (hz : Tight η n z v) (ha : Tight η n a w) :
    p η n (u+x) x * p η n (v+z) z * p η n (u+z) a ≤ 8 * p η n (v+z) x := by
  calc
    _ ≤ 2 * term η n (u+x) x u * (2 * term η n (v+z) z v) *
        (2 * term η n (u+z) a w) := by
      have h₁ := upper η (add_comm x u) hx
      have h₂ := upper η (add_comm z v) hz
      have h₃ := upper η hq'.symm ha
      exact mul_le_mul (mul_le_mul h₁ h₂ (p_nn η _ _ _) ((p_nn η _ _ _).trans h₁))
        h₃ (p_nn η _ _ _) (mul_nonneg ((p_nn η _ _ _).trans h₁) ((p_nn η _ _ _).trans h₂))
    _ = 8 * (term η n (u+x) a v * term η n (u+z) z u * term η n (v+z) x w) := by
      unfold term
      ring
    _ ≤ 8 * (p η n (u+x) a * p η n (u+z) z * p η n (v+z) x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul (lower η hq.symm) (lower η (add_comm z u))
          (term_nn η _ _ _ _) (p_nn η _ _ _))
        (lower η ((add_comm x w).trans hs.symm)) (term_nn η _ _ _ _)
          (mul_nonneg (p_nn η _ _ _) (p_nn η _ _ _))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (p_nn η _ _ _)
      ((mul_le_of_le_one_left (p_nn η _ _ _) (p_le_one η hn _ _)).trans (p_le_one η hn _ _)))
      (by norm_num)

theorem transfer {i j : I} {t s : Pair I G} (ht : 0 < twins η i j (t,s))
    (hx : exp (-L) ≤ p η (Fintype.card I) (∑ k, t.1 k) (t.1 i))
    (hz : exp (-(10*L)) ≤ p η (Fintype.card I) (rest t.2 j + s.1 i) (s.1 i))
    (h₁ : Tight η (Fintype.card I) (t.1 i) (rest t.1 i))
    (h₂ : Tight η (Fintype.card I) (s.1 i) (rest t.2 j))
    (h₃ : Tight η (Fintype.card I) (s.2 j) (rest s.2 j))
    (he : ¬ mismatch i j (t,s)) :
    (exp (-L) * exp (-(10*L))) *
      p η (Fintype.card I) (rest t.1 i + s.1 i) (t.2 j) ≤
      8 * p η (Fintype.card I) (rest t.2 j + s.1 i) (t.1 i) := by
  obtain ⟨ht,hs,hr,ha⟩ := twins_pos η i j ht
  have he' := sum_match η i j hs
  rw [hr,ha] at he'
  rw [ha] at h₃
  rw [← rest_add t.1 i] at hx
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hx hz (exp_pos _).le (p_nn η _ _ _))
    (p_nn η _ _ _)).trans (transpose η (Fintype.card_pos_iff.mpr ⟨i⟩) (sum_match η i j ht)
      he' (not_not.mp he) h₁ h₂ h₃)

end LogRank.MonoidRows.Symmetry
