import Mathlib

/-!
# Claims from Émilie du Châtelet's "What the Certificate Proves"

Source essay: `/workspace/emilie-essays/what-the-certificate-proves.md`.

Three small machine-checked theorems:

1. `kepler_second_law` — Principia I.1, differential form (essay §2).
2. `elastic_collision_unique`, `elastic_collision_solution_conserves`
   — both `mv` and `mv²` are conserved and jointly fix the outcome (essay §3).
3. `gravesande_depth`, `gravesande_depth_scaling` — the depth of a dent goes as v² (essay §3).

Each theorem proves the *model*, not the world (essay §3).  The assumptions are
stated as hypotheses and listed in `REPORT.md`.
-/

open Matrix  -- for the `⨯₃` notation of `crossProduct`

namespace Chatelet

/-! ## 1. Principia, Book I, Proposition 1 (equal areas) — essay §2 -/

/-- **Principia I.1, differential form (Kepler's second law).**
Essay §2: "the derivative of r × r′ is r′ × r′ + r × r″. The first term is zero because any
vector crossed with itself is zero. The second is zero because the force is central."

Assumptions (the essay's "differentiability ... must be assumed outright"):
* the position `r : ℝ → ℝ³` is differentiable, and so is its velocity `deriv r`;
* the force is central: `r t × r'' t = 0` for every `t` (acceleration parallel to position).

Conclusion: the angular-momentum-per-mass vector `r × r'` is constant in time, i.e. the
areal velocity `½ |r × r'|` is constant (equal areas in equal times).  The swept area as an
integral is *not* formalised; the constancy of `r × r'` is the content of the proposition
in differential form. -/
theorem kepler_second_law (r : ℝ → Fin 3 → ℝ)
    (hr : Differentiable ℝ r) (hr' : Differentiable ℝ (deriv r))
    (hcentral : ∀ t, r t ⨯₃ deriv (deriv r) t = 0) :
    ∃ L : Fin 3 → ℝ, ∀ t, r t ⨯₃ deriv r t = L := by
  -- derivative of t ↦ r t × r' t is r' × r' + r × r''  (product rule, componentwise)
  have key : ∀ t, HasDerivAt (fun s => r s ⨯₃ deriv r s)
      (deriv r t ⨯₃ deriv r t + r t ⨯₃ deriv (deriv r) t) t := by
    intro t
    have h1 : ∀ i, HasDerivAt (fun s => r s i) (deriv r t i) t := fun i =>
      hasDerivAt_pi.1 (hr t).hasDerivAt i
    have h2 : ∀ i, HasDerivAt (fun s => deriv r s i) (deriv (deriv r) t i) t := fun i =>
      hasDerivAt_pi.1 (hr' t).hasDerivAt i
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have := ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
      simp only [cross_apply, Pi.add_apply]
      refine this.congr_deriv ?_
      simp; ring
    · have := ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
      simp only [cross_apply, Pi.add_apply]
      refine this.congr_deriv ?_
      simp; ring
    · have := ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
      simp only [cross_apply, Pi.add_apply]
      refine this.congr_deriv ?_
      simp; ring
  have hd : Differentiable ℝ (fun s => r s ⨯₃ deriv r s) := fun t => (key t).differentiableAt
  have hz : ∀ t, deriv (fun s => r s ⨯₃ deriv r s) t = 0 := by
    intro t
    rw [(key t).deriv, cross_self, hcentral t, add_zero]
  refine ⟨r 0 ⨯₃ deriv r 0, fun t => ?_⟩
  exact is_const_of_deriv_eq_zero hd hz t 0

/-! ## 2. Living force: the 1D elastic collision — essay §3 -/

/-- **Both `mv` and `mv²` are conserved, and together they determine the outcome.**
Essay §3: the Cartesians measured force by `mv`, the Leibnizians by `mv²`.  For a 1D
collision of masses `m₁, m₂ > 0` with initial velocities `u₁ ≠ u₂`, suppose the final
velocities `v₁, v₂` conserve momentum and `m u²` (equivalently `½ m u²`) and that something
actually happened, `(v₁,v₂) ≠ (u₁,u₂)`.  Then the final velocities are the textbook
elastic-collision formulas. -/
theorem elastic_collision_unique (m₁ m₂ u₁ u₂ v₁ v₂ : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (_hu : u₁ ≠ u₂)
    (hp : m₁ * u₁ + m₂ * u₂ = m₁ * v₁ + m₂ * v₂)
    (he : m₁ * u₁ ^ 2 + m₂ * u₂ ^ 2 = m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2)
    (hne : (v₁, v₂) ≠ (u₁, u₂)) :
    v₁ = ((m₁ - m₂) * u₁ + 2 * m₂ * u₂) / (m₁ + m₂) ∧
    v₂ = ((m₂ - m₁) * u₂ + 2 * m₁ * u₁) / (m₁ + m₂) := by
  have hsum : m₁ + m₂ ≠ 0 := by positivity
  -- v₁ ≠ u₁ : otherwise momentum forces v₂ = u₂
  have h1 : v₁ ≠ u₁ := by
    intro h
    apply hne
    subst h
    have : m₂ * v₂ = m₂ * u₂ := by linarith
    have := mul_left_cancel₀ hm₂.ne' this
    rw [this]
  have hsub : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr h1
  -- m₁(u₁-v₁) = m₂(v₂-u₂)   and   m₁(u₁²-v₁²) = m₂(v₂²-u₂²)
  have A : m₁ * (u₁ - v₁) = m₂ * (v₂ - u₂) := by linarith
  have B : m₁ * (u₁ - v₁) * (u₁ + v₁) = m₂ * (v₂ - u₂) * (v₂ + u₂) := by nlinarith
  -- cancel the common nonzero factor (u₁ - v₁)·m₁ = m₂(v₂-u₂)
  have hC : u₁ + v₁ = v₂ + u₂ := by
    have hne0 : m₁ * (u₁ - v₁) ≠ 0 := mul_ne_zero hm₁.ne' (by
      intro h; apply hsub; linarith)
    rw [A] at B hne0
    exact mul_left_cancel₀ hne0 B
  have hv2 : v₂ = u₁ + v₁ - u₂ := by linarith
  have hv1 : v₁ * (m₁ + m₂) = (m₁ - m₂) * u₁ + 2 * m₂ * u₂ := by
    rw [hv2] at hp; nlinarith
  refine ⟨by field_simp; linarith, ?_⟩
  have : v₂ * (m₁ + m₂) = (m₂ - m₁) * u₂ + 2 * m₁ * u₁ := by
    rw [hv2]; nlinarith
  field_simp; linarith

/-- **Compatibility.** The formulas above do conserve both momentum `m u` and `m u²`:
the two conservation laws are consistent with one another (a genuine collision law exists). -/
theorem elastic_collision_solution_conserves (m₁ m₂ u₁ u₂ : ℝ) (hsum : m₁ + m₂ ≠ 0) :
    let v₁ := ((m₁ - m₂) * u₁ + 2 * m₂ * u₂) / (m₁ + m₂)
    let v₂ := ((m₂ - m₁) * u₂ + 2 * m₁ * u₁) / (m₁ + m₂)
    m₁ * u₁ + m₂ * u₂ = m₁ * v₁ + m₂ * v₂ ∧
    m₁ * u₁ ^ 2 + m₂ * u₂ ^ 2 = m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2 := by
  intro v₁ v₂
  constructor <;> (simp only [v₁, v₂]; field_simp; ring)

/-- **Each law alone is too weak.** Equal masses 1, velocities 1 and 0: the perfectly
inelastic outcome `(½, ½)` conserves `mv` but not `mv²`.  So momentum alone does not fix the
outcome; adding `mv²` conservation is what does (essay §3: both parties measured something real). -/
theorem momentum_alone_not_energy :
    (1 : ℝ) * 1 + 1 * 0 = 1 * (1/2) + 1 * (1/2) ∧
    (1 : ℝ) * 1 ^ 2 + 1 * 0 ^ 2 ≠ 1 * (1/2) ^ 2 + 1 * (1/2) ^ 2 := by
  norm_num

/-! ## 3. 's Gravesande's clay — essay §3 -/

/-- Depth reached by a body of mass `m` and speed `v` against a constant force `F`. -/
noncomputable def depth (m F v : ℝ) : ℝ := m * v ^ 2 / (2 * F)

/-- **Constant-deceleration model.**  ASSUMED (this is the model, not the world): the clay
exerts a constant resisting force `F > 0`, so the body of mass `m > 0` decelerates uniformly
at `a = F/m` (Newton's second law).  Position `x t = v t - (F/m) t²/2`, velocity
`x'(t) = v - (F/m) t`.  Then the velocity vanishes at `T = m v / F` and the depth there is
`m v² / (2F)`. -/
theorem gravesande_depth (m F v : ℝ) (hm : 0 < m) (hF : 0 < F) :
    let x : ℝ → ℝ := fun t => v * t - (F / m) * t ^ 2 / 2
    let T : ℝ := m * v / F
    (∀ t, HasDerivAt x (v - (F / m) * t) t) ∧
    (v - (F / m) * T = 0) ∧ x T = depth m F v := by
  intro x T
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have h := ((hasDerivAt_id t).const_mul v).sub (((hasDerivAt_pow 2 t).const_mul (F / m)).div_const 2)
    refine h.congr_deriv ?_
    simp; ring
  · simp only [T]; field_simp; ring
  · simp only [x, T, depth]; field_simp; ring

/-- **Work–energy form.**  ASSUMED: kinetic energy `½ m v²` is entirely spent against the
constant force over the depth, `F d = ½ m v²` (equivalently `v² = 2 a d` with `a = F/m`).
Then `d = m v² / (2F)`. -/
theorem gravesande_work_energy (m F v d : ℝ) (hF : 0 < F)
    (h : F * d = (1 / 2) * m * v ^ 2) : d = depth m F v := by
  unfold depth
  field_simp
  linarith

/-- **The dent goes as the square of the speed.**  At twice the speed the depth is four times as
great; more generally, speed `k v` gives depth `k² · depth(v)`. -/
theorem gravesande_depth_scaling (m F v k : ℝ) (hF : 0 < F) :
    depth m F (k * v) = k ^ 2 * depth m F v := by
  unfold depth
  field_simp

theorem gravesande_double_speed (m F v : ℝ) (hF : 0 < F) :
    depth m F (2 * v) = 4 * depth m F v := by
  rw [gravesande_depth_scaling m F v 2 hF]; norm_num

end Chatelet

#print axioms Chatelet.kepler_second_law
#print axioms Chatelet.elastic_collision_unique
#print axioms Chatelet.elastic_collision_solution_conserves
#print axioms Chatelet.momentum_alone_not_energy
#print axioms Chatelet.gravesande_depth
#print axioms Chatelet.gravesande_work_energy
#print axioms Chatelet.gravesande_depth_scaling
#print axioms Chatelet.gravesande_double_speed
