import MLEJets.Bridge.P1CorVerifyPeriodic

/-!
# `cor:verify`(b), periodic designs, part 40: from two-sided quadratic bounds to `GdPeriodicInfoConcl`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (end of the information part): the upper bound
(`upper_limsup`) and the lower bound (taper test, parts 31-39) in the quadratic-form form
`(1−ε)Q_Ĩ(Δu) − ε ≤ Q_I(Δu) ≤ (1+ε)Q_Ĩ(Δu) + ε` eventually, with `Q_Ĩ(Δ_nu)` eventually bounded, give
`Δ(I − Ĩ)Δ → 0` entrywise (`Δ_{n,a} = Ĩ_{n,aa}^{-1/2}`).

* `sub_tendsto_zero_of_sandwich`: scalar version (`Q_n − R_n → 0`);
* `entry_tendsto_of_quad`: polarisation (`u ↦ uᵀM_nu → 0` for all `u`, `M_n` symmetric ⇒ `M_n → 0` entrywise);
* **`gdPeriodicInfoConcl_of_sandwich`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Periodic

open Filter Topology Matrix

lemma sub_tendsto_zero_of_sandwich {Q R : ℕ → ℝ}
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, Q n ≤ (1 + ε) * R n + ε)
    (hlo : ∀ ε > 0, ∀ᶠ n in atTop, (1 - ε) * R n - ε ≤ Q n)
    (hR : ∃ Bd, ∀ᶠ n in atTop, |R n| ≤ Bd) :
    Tendsto (fun n => Q n - R n) atTop (𝓝 0) := by
  obtain ⟨Bd, hB⟩ := hR
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set B' := max Bd 0 + 1
  have hB' : 0 < B' := by positivity
  have hε : 0 < δ / (2 * B') := by positivity
  filter_upwards [hup _ hε, hlo _ hε, hB] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_lt]
  have h3' : |R n| ≤ B' - 1 := by simp only [B', add_sub_cancel_right]; exact h3.trans (le_max_left _ _)
  have hRle := abs_le.1 h3'
  have e : δ / (2 * B') * B' = δ / 2 := by field_simp
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hRle.1 hε.le, mul_le_mul_of_nonneg_left hRle.2 hε.le]

variable {q : ℕ}

/-- The bilinear form `B(u,v) = Σ_a Σ_b u_a v_b M_{ab}`. -/
def qbil (M : Matrix (Fin q) (Fin q) ℝ) (u v : Fin q → ℝ) : ℝ := ∑ a, ∑ b, u a * v b * M a b

lemma qbil_add_add (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ = M) (u v : Fin q → ℝ) :
    qbil M (u + v) (u + v) = qbil M u u + qbil M v v + 2 * qbil M u v := by
  have hs : qbil M v u = qbil M u v := by
    unfold qbil; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : M b a = M a b := by
      have := congrFun (congrFun hM a) b; simpa [Matrix.transpose_apply] using this
    rw [this]; ring
  have : qbil M (u + v) (u + v) = qbil M u u + qbil M v v + qbil M u v + qbil M v u := by
    unfold qbil
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [this, hs]; ring

lemma qbil_single (M : Matrix (Fin q) (Fin q) ℝ) (a b : Fin q) :
    qbil M (Pi.single a 1) (Pi.single b 1) = M a b := by
  unfold qbil
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

lemma entry_tendsto_of_quad (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ n, (M n)ᵀ = M n)
    (hQ : ∀ u, Tendsto (fun n => qbil (M n) u u) atTop (𝓝 0)) (a b : Fin q) :
    Tendsto (fun n => M n a b) atTop (𝓝 0) := by
  have e : ∀ n, M n a b = (qbil (M n) (Pi.single a 1 + Pi.single b 1) (Pi.single a 1 + Pi.single b 1) -
      qbil (M n) (Pi.single a 1) (Pi.single a 1) - qbil (M n) (Pi.single b 1) (Pi.single b 1)) / 2 := by
    intro n; rw [qbil_add_add _ (hM n), ← qbil_single (M n) a b]; ring
  simp_rw [e]
  have := (((hQ (Pi.single a 1 + Pi.single b 1)).sub (hQ (Pi.single a 1))).sub (hQ (Pi.single b 1))).div_const 2
  simpa using this

/-- **Two-sided quadratic bounds ⇒ `GdPeriodicInfoConcl`.** With `Δ_{n,a} = Ĩ_{n,aa}^{-1/2}`, `I_n`, `Ĩ_n`
symmetric: if for every `u` and `ε > 0` eventually `(1−ε)Q_Ĩ − ε ≤ Q_I ≤ (1+ε)Q_Ĩ + ε` at `Δ_nu`, and `Q_Ĩ(Δ_nu)`
is eventually bounded, then `Δ_n(I_n − Ĩ_n)Δ_n → 0`. -/
theorem gdPeriodicInfoConcl_of_sandwich (I It : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hI : ∀ n, (I n)ᵀ = I n) (hIt : ∀ n, (It n)ᵀ = It n)
    (hup : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) ≤
      (1 + ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) + ε)
    (hlo : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) - ε ≤
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a))
    (hbd : ∀ u : Fin q → ℝ, ∃ Bd, ∀ᶠ n in atTop,
      |qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a)| ≤ Bd) :
    GdPeriodicInfoConcl I It := by
  set M : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => Matrix.of fun a b =>
    It n a a ^ (-(1 : ℝ) / 2) * (I n a b - It n a b) * It n b b ^ (-(1 : ℝ) / 2) with hMdef
  have hMs : ∀ n, (M n)ᵀ = M n := by
    intro n; ext a b
    have h1 := congrFun (congrFun (hI n) a) b
    have h2 := congrFun (congrFun (hIt n) a) b
    simp only [Matrix.transpose_apply] at h1 h2
    simp only [hMdef, Matrix.transpose_apply, Matrix.of_apply, h1, h2]; ring
  have hQ : ∀ u, Tendsto (fun n => qbil (M n) u u) atTop (𝓝 0) := by
    intro u
    have key := sub_tendsto_zero_of_sandwich (hup u) (hlo u) (hbd u)
    refine key.congr fun n => ?_
    simp only [qbil, hMdef, Matrix.of_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  intro a b
  simpa [hMdef] using entry_tendsto_of_quad M hMs hQ a b

end MLEJets.Periodic
