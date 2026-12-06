import Mathlib

/-!
# Three checks for biologists (Émilie du Châtelet likeness, 6 Dec 2026)

Each theorem checks the *shape* of an argument, never a biological fact.
The facts sit in the hypotheses; Lean only certifies that the conclusion follows from them.
-/

namespace ForBiologists

/-! ## Lecture I. Sufficient reason as symmetry

A developmental rule `f` sends a state of the embryo to an outcome.  `σ` mirrors a state left
to right and `τ` mirrors an outcome.  The hypothesis `hf` says the rule itself plays no favourites:
mirror the state and you get the mirrored outcome. -/

/-- If the state is mirror-symmetric, so is the outcome. -/
theorem symmetric_cause_symmetric_effect {S O : Type} (σ : S → S) (τ : O → O) (f : S → O)
    (hf : ∀ s, f (σ s) = τ (f s)) (s : S) (hs : σ s = s) : τ (f s) = f s := by
  rw [← hf, hs]

/-- Contrapositive, the form a biologist uses: an asymmetric outcome (a heart on the left)
needs an asymmetry somewhere in the state that produced it.  It says *that* there is one,
never *which*. -/
theorem asymmetric_effect_needs_asymmetric_cause {S O : Type} (σ : S → S) (τ : O → O)
    (f : S → O) (hf : ∀ s, f (σ s) = τ (f s)) (s : S) (h : τ (f s) ≠ f s) : σ s ≠ s :=
  fun hs => h (symmetric_cause_symmetric_effect σ τ f hf s hs)

/-- Archimedes' balance.  `tilt a b` is the tilt with weight `a` left and `b` right; swapping
the weights reverses the tilt.  Then equal weights give no tilt. -/
theorem archimedes_balance (tilt : ℝ → ℝ → ℝ) (hswap : ∀ a b, tilt b a = - tilt a b) (w : ℝ) :
    tilt w w = 0 := by
  have := hswap w w
  linarith

/-! ## Lecture II. A geometric line versus a body with determinate parts -/

/-- Achilles, ten times faster, gives the tortoise one league: the stretches he must run are
`(1/10)^n` leagues, and they sum to `10/9`, one league and a ninth (Gregory of Saint-Vincent,
as the 1740 *Institutions* §171 reports).  Infinitely many steps, a finite distance. -/
theorem achilles : ∑' n : ℕ, ((1 : ℝ) / 10) ^ n = 10 / 9 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- A body with a determinate number `n` of parts (cells in a colony, atoms in a crystal)
cannot be halved without end: after `n` halvings nothing whole is left. -/
theorem determinate_parts_halving_ends (n : ℕ) : n / 2 ^ n = 0 :=
  Nat.div_eq_of_lt (Nat.lt_two_pow_self)

/-- A geometric length can: every halving of a positive length is still positive. -/
theorem geometric_halving_never_ends (L : ℝ) (hL : 0 < L) (k : ℕ) : 0 < L / 2 ^ k := by
  positivity

/-! ## Lecture III. Two measures, one experiment

A body of mass `m`, speed `v`, stopped by a constant resisting force `F` (the ASSUMED model).
The same stopping gives one law if you sum the force over time and another if you sum it over
distance.  Which one you call "force" is a definition, not an experiment. -/

/-- Summed over time: the stopping time is `m v / F`, so `F · T = m v` (momentum). -/
theorem over_time (m F v : ℝ) (hF : F ≠ 0) : F * (m * v / F) = m * v := by
  field_simp

/-- Summed over distance: the stopping depth is `m v² / 2F`, so `F · d = ½ m v²` (energy). -/
theorem over_distance (m F v : ℝ) (hF : F ≠ 0) : F * (m * v ^ 2 / (2 * F)) = m * v ^ 2 / 2 := by
  field_simp

/-- Double the speed: twice the stopping time, four times the depth.  Both camps' numbers are
true in the same model. -/
theorem double_speed (m F v : ℝ) :
    m * (2 * v) / F = 2 * (m * v / F) ∧ m * (2 * v) ^ 2 / (2 * F) = 4 * (m * v ^ 2 / (2 * F)) := by
  constructor <;> ring

end ForBiologists

#print axioms ForBiologists.symmetric_cause_symmetric_effect
#print axioms ForBiologists.asymmetric_effect_needs_asymmetric_cause
#print axioms ForBiologists.archimedes_balance
#print axioms ForBiologists.achilles
#print axioms ForBiologists.determinate_parts_halving_ends
#print axioms ForBiologists.geometric_halving_never_ends
#print axioms ForBiologists.over_time
#print axioms ForBiologists.over_distance
#print axioms ForBiologists.double_speed
