import MLEJets.NlBetaQuEnvR
import MLEJets.NlBetaQuNorming
import MLEJets.NlBetaLogBook
import MLEJets.NlPbBook
import MLEJets.Bridge.P1QuPbConcrete

/-!
# The band quadratic form `Q_K` controls `|u|²` on `𝒰ₙ` (the identification bound of (ID1) from the band bound)

Paper: `supp/part1.tex`, proof of `prop:quident` and of `prop:qumle` (*(K) on `Uₙ`*): `ass:nlbeta`(iv) gives
`∫(r^≤)² ≥ cQ^{(K)} − C`, and `Q^{(K)} ≥ c|u|²` in the norming `Δ` at `K ≍ n^{1/d}`.

With `Q_K(u) = (c_K² + δ_β²)K^d + Σ_{b≠τ,β}δ_b²b_{γ_b}(K)²`, `δ = ϑ(n,u) − ϑ₀`, `c_K = e^{δ_τ − 2δ_βlog K} − 1`:

* `sq_comb_lower` (general): `εA(p+q)² + As² ≥ c(Ap² + As²)` when `q² ≤ M²s²`, `c = min(ε/(2(1+2εM²)), ½)`;
* `abs_exp_sub_one_ge`: `|e^x − 1| ≥ e^{-B}|x|` for `|x| ≤ B`;
* **`Q_lower`**: on `𝒰ₙ` with `bₙlog(1+A) ≤ B_b`, `1 ≤ K ≤ A`, if `c_τ ≤ K^dΔ_τ²`, `c_β ≤ K^dΔ_β²`,
  `c_b ≤ Δ_b²b_{γ_b}(K)²` (`b ≠ τ, β`) and `|Lₙ − log K| ≤ M̄`, then `Q_K(u) ≥ c|u|²` with `c` depending only on these
  constants and `B_m`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `εA(p+q)² + As² ≥ c(Ap² + As²)` for `q² ≤ M²s²`, `c = min(ε/(2(1+2εM²)), ½)`. -/
theorem sq_comb_lower {ε A M p q s : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hq : q ^ 2 ≤ M ^ 2 * s ^ 2) :
    min (ε / (2 * (1 + 2 * ε * M ^ 2))) (1 / 2) * (A * p ^ 2 + A * s ^ 2) ≤
      ε * A * (p + q) ^ 2 + A * s ^ 2 := by
  set D := 1 + 2 * ε * M ^ 2
  have hD : 1 ≤ D := by simp only [D]; nlinarith [sq_nonneg M]
  have hD0 : 0 < D := by linarith
  set lam := 1 / D
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [div_le_one hD0]; exact hD
  have hlamM : lam * ε * M ^ 2 ≤ 1 / 2 := by
    simp only [lam, D]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg M]
  have hpq : p ^ 2 / 2 - q ^ 2 ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p + 2 * q)]
  have h1 : lam * (ε * A * (p ^ 2 / 2 - q ^ 2)) ≤ ε * A * (p + q) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ ε * A)
    have h0 : 0 ≤ ε * A * (p + q) ^ 2 := by positivity
    calc lam * (ε * A * (p ^ 2 / 2 - q ^ 2)) ≤ lam * (ε * A * (p + q) ^ 2) :=
          mul_le_mul_of_nonneg_left this hlam0.le
      _ ≤ 1 * (ε * A * (p + q) ^ 2) := mul_le_mul_of_nonneg_right hlam1 h0
      _ = _ := one_mul _
  have h2 : lam * ε * A * q ^ 2 ≤ A * s ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ lam * ε * A)
    have h3 : lam * ε * A * (M ^ 2 * s ^ 2) = (lam * ε * M ^ 2) * (A * s ^ 2) := by ring
    have h4 : (lam * ε * M ^ 2) * (A * s ^ 2) ≤ 1 / 2 * (A * s ^ 2) :=
      mul_le_mul_of_nonneg_right hlamM (by positivity)
    linarith
  have hc1 : min (ε / (2 * D)) (1 / 2) ≤ lam * ε / 2 := by
    refine (min_le_left _ _).trans (le_of_eq ?_)
    simp only [lam]; field_simp
  have hc2 : min (ε / (2 * D)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hc0 : 0 ≤ min (ε / (2 * D)) (1 / 2) := le_min (by positivity) (by norm_num)
  have hAp : 0 ≤ A * p ^ 2 := by positivity
  have hAs : 0 ≤ A * s ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_right hc1 hAp
  have e2 := mul_le_mul_of_nonneg_right hc2 hAs
  nlinarith

/-- `|e^x − 1| ≥ e^{-B}|x|` for `|x| ≤ B`. -/
theorem abs_exp_sub_one_ge {x B : ℝ} (hx : |x| ≤ B) : Real.exp (-B) * |x| ≤ |Real.exp x - 1| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have := Real.add_one_le_exp x
    have : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg x])
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    -- `1 − e^x = e^x(e^{-x} − 1) ≥ e^x(−x) ≥ e^{-B}(−x)`
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-B) ≤ Real.exp x := Real.exp_le_exp.2 (by rw [abs_of_nonpos h] at hx; linarith)
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hx0 : 0 ≤ -x := by linarith
    nlinarith [Real.exp_pos x]

lemma norm_sq_le_sum_sq {q : ℕ} (u : Fin q → ℝ) : ‖u‖ ^ 2 ≤ ∑ a, u a ^ 2 := by
  have hs : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h : ‖u‖ ≤ Real.sqrt (∑ a, u a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => u a ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (∑ a, u a ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt hs

/-- The constant of `Q_lower`. -/
def cQf (Bm Mb cτ cβ cb : ℝ) : ℝ :=
  min (min (min (Real.exp (-Bm) ^ 2 / (2 * (1 + 2 * Real.exp (-Bm) ^ 2 * (2 * Mb) ^ 2))) (1 / 2) * cτ)
    (min (Real.exp (-Bm) ^ 2 / (2 * (1 + 2 * Real.exp (-Bm) ^ 2 * (2 * Mb) ^ 2))) (1 / 2) * cβ)) cb

lemma cQf_pos {Bm Mb cτ cβ cb : ℝ} (hτ : 0 < cτ) (hβ : 0 < cβ) (hb : 0 < cb) : 0 < cQf Bm Mb cτ cβ cb := by
  unfold cQf
  have h0 : 0 < min (Real.exp (-Bm) ^ 2 / (2 * (1 + 2 * Real.exp (-Bm) ^ 2 * (2 * Mb) ^ 2))) (1 / 2) :=
    lt_min (by positivity) (by norm_num)
  exact lt_min (lt_min (mul_pos h0 hτ) (mul_pos h0 hβ)) hb

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma dlt_coord (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (a : Fin q) :
    P.dlt L Δ n u a = Δ n a * u a + if a = P.iτ then 2 * L n * (Δ n P.iβ * u P.iβ) else 0 := by
  simp only [dlt, cptN, Pi.add_apply, add_sub_cancel_left, P.cclm_coord]

set_option maxHeartbeats 1000000 in
/-- **`Q_K(u) ≥ c|u|²` on `𝒰ₙ`** (see the module docstring). -/
theorem Q_lower (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ)
    {R CF BH : ℝ} (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH) (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb K : ℝ} (hbA : b n * Real.log (1 + A) ≤ Bb) (hK1 : 1 ≤ K) (hKA : K ≤ A)
    {cτ cβ cb Mb : ℝ} (hcτ : 0 < cτ) (hcβ : 0 < cβ) (hcb : 0 < cb)
    (hτ : cτ ≤ K ^ d * Δ n P.iτ ^ 2) (hβ : cβ ≤ K ^ d * Δ n P.iβ ^ 2)
    (hb : ∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ Δ n a ^ 2 * bSqP d (γ a) K) (hM : |L n - Real.log K| ≤ Mb) :
    cQf ((1 + CF) * R + BH + 2 * Bb) Mb cτ cβ cb * ‖u‖ ^ 2 ≤
      (P.cKT L Δ n u K ^ 2 + P.dlt L Δ n u P.iβ ^ 2) * K ^ d + ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := by
  classical
  unfold cQf
  set Bm := (1 + CF) * R + BH + 2 * Bb with hBm
  have hK0 : 0 < K := by linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨hθ, hbu⟩ := hu
  have hCF := hN.CF_nonneg
  have hBH := hN.BH_nonneg
  have hR := hN.R_nonneg
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hbu
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have hBb : 0 ≤ Bb := le_trans (mul_nonneg hb0 hlogA) hbA
  set δ := P.dlt L Δ n u
  have hδβ : |δ P.iβ| ≤ b n := by
    simp only [δ, dlt]; rw [P.cptN_beta]; simpa using hbu
  have hδa : ∀ a, |δ a| ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => |P.cptN L Δ n u a - P.ϑ0 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (hN.bdd _ hθ)
  have hRR : R ≤ (1 + CF) * R := by nlinarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogKA : Real.log K ≤ Real.log (1 + A) := Real.log_le_log hK0 (by linarith)
  have hψK : |δ P.iτ - 2 * δ P.iβ * Real.log K| ≤ Bm := by
    have h1 : |2 * δ P.iβ * Real.log K| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hlogK0]
      have : |δ P.iβ| * Real.log K ≤ b n * Real.log (1 + A) := mul_le_mul hδβ hlogKA hlogK0 hb0
      linarith
    have h2 := hδa P.iτ
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log K| := abs_sub _ _
      _ ≤ _ := by linarith
  -- the centring constant
  set x := δ P.iτ - 2 * δ P.iβ * Real.log K
  have hcK : Real.exp (-Bm) ^ 2 * x ^ 2 ≤ P.cKT L Δ n u K ^ 2 := by
    have h := abs_exp_sub_one_ge hψK
    have h0 : 0 ≤ Real.exp (-Bm) * |x| := by positivity
    have : (Real.exp (-Bm) * |x|) ^ 2 ≤ |Real.exp x - 1| ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [mul_pow, sq_abs, sq_abs] at this
    simpa [cKT, x, δ] using this
  have hxe : x = Δ n P.iτ * u P.iτ + 2 * (Δ n P.iβ * u P.iβ) * (L n - Real.log K) := by
    simp only [x, δ, P.dlt_coord, ite_eq_right P.τβ.symm, add_zero, ite_true]; ring
  have hδβe : δ P.iβ = Δ n P.iβ * u P.iβ := by simp only [δ, P.dlt_coord, ite_eq_right P.τβ.symm, add_zero]
  -- the τ–β block
  set ε := Real.exp (-Bm) ^ 2
  have hε : 0 < ε := by positivity
  have hKd : 0 ≤ K ^ d := by positivity
  have hblock := sq_comb_lower (ε := ε) (A := K ^ d) (M := 2 * Mb) (p := Δ n P.iτ * u P.iτ)
    (q := 2 * (Δ n P.iβ * u P.iβ) * (L n - Real.log K)) (s := Δ n P.iβ * u P.iβ) hε hKd (by
      have h1 : (L n - Real.log K) ^ 2 ≤ Mb ^ 2 := by
        have := sq_abs (L n - Real.log K) ▸ pow_le_pow_left₀ (abs_nonneg _) hM 2
        exact this
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (Δ n P.iβ * u P.iβ) ^ 2)
      nlinarith)
  set c0 := min (ε / (2 * (1 + 2 * ε * (2 * Mb) ^ 2))) (1 / 2)
  have hc0 : 0 ≤ c0 := le_min (by positivity) (by norm_num)
  -- the coordinatewise bounds
  have hτu : cτ * u P.iτ ^ 2 ≤ K ^ d * (Δ n P.iτ * u P.iτ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hτ (sq_nonneg (u P.iτ)); nlinarith
  have hβu : cβ * u P.iβ ^ 2 ≤ K ^ d * (Δ n P.iβ * u P.iβ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hβ (sq_nonneg (u P.iβ)); nlinarith
  set cm := min (min (c0 * cτ) (c0 * cβ)) cb
  have hcm0 : 0 ≤ cm := le_min (le_min (by positivity) (by positivity)) hcb.le
  -- the power part, coordinatewise
  have hpow : ∀ a, a ≠ P.iτ → a ≠ P.iβ → cm * u a ^ 2 ≤ P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := by
    intro a h1 h2
    have hv : P.BvT L Δ n u a = |Δ n a * u a| := by
      have hn : ¬(a = P.iτ ∨ a = P.iβ) := by push Not; exact ⟨h1, h2⟩
      simp only [BvT, ite_eq_right hn, δ, P.dlt_coord, ite_eq_right h1, add_zero]
    have hg : P.γT γ a = γ a := by simp [γT, h1, h2]
    rw [hv, hg, sq_abs]
    have := mul_le_mul_of_nonneg_right (hb a h1 h2) (sq_nonneg (u a))
    have : cm * u a ^ 2 ≤ cb * u a ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    nlinarith
  -- assemble
  have hsplit : cm * ∑ a, u a ^ 2 ≤ c0 * (K ^ d * (Δ n P.iτ * u P.iτ) ^ 2 + K ^ d * (Δ n P.iβ * u P.iβ) ^ 2) +
      ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := by
    rw [Finset.mul_sum]
    have hT : ∀ a, cm * u a ^ 2 ≤ (if a = P.iτ then c0 * (K ^ d * (Δ n P.iτ * u P.iτ) ^ 2) else 0) +
        (if a = P.iβ then c0 * (K ^ d * (Δ n P.iβ * u P.iβ) ^ 2) else 0) +
        P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := fun a => by
      have hB0 : 0 ≤ P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := mul_nonneg (sq_nonneg _) (by
        unfold bSqP; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
      by_cases h1 : a = P.iτ
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right P.τβ]
        have : cm * u P.iτ ^ 2 ≤ c0 * cτ * u P.iτ ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left hτu hc0
        nlinarith
      · by_cases h2 : a = P.iβ
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl]
          have : cm * u P.iβ ^ 2 ≤ c0 * cβ * u P.iβ ^ 2 :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left hβu hc0
          nlinarith
        · rw [ite_eq_right h1, ite_eq_right h2]
          have := hpow a h1 h2
          linarith
    refine (Finset.sum_le_sum fun a _ => hT a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P.iτ,
      Finset.sum_ite_eq' Finset.univ P.iβ, ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    ring
  have hQ : c0 * (K ^ d * (Δ n P.iτ * u P.iτ) ^ 2 + K ^ d * (Δ n P.iβ * u P.iβ) ^ 2) ≤
      (P.cKT L Δ n u K ^ 2 + δ P.iβ ^ 2) * K ^ d := by
    refine hblock.trans ?_
    rw [hδβe]
    have := mul_le_mul_of_nonneg_left hcK hKd
    rw [hxe] at this
    nlinarith
  have hfin : cm * ‖u‖ ^ 2 ≤ cm * ∑ a, u a ^ 2 := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq u) hcm0
  linarith

/-! ### The norming weights `∫_{|ω|<n^{1/d}}m_a²` -/

lemma menvβ_tau (hd : 0 < d) (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (n : ℕ) :
    P.menvβ Kd γ n P.iτ = Kd n * volume.real (ball (0 : E) 1) := by
  rw [← integral_ball_one hd]
  unfold menvβ mfun
  simp

lemma menvβ_beta_le (hd : 1 ≤ d) (Kd : ℕ → ℕ) (γ : Fin q → ℝ) {n : ℕ} (hK1 : 1 ≤ Kd n) :
    P.menvβ Kd γ n P.iβ ≤ intSConst (volume : Measure E) 2 * Kd n := by
  have hd0 : 0 < d := hd
  set s : ℝ := (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
  have hs1 : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast hK1) (by positivity)
  have hs0 : 0 < s := by linarith
  have hm : ∀ ω : E, P.mfun Kd γ n P.iβ ω = lamE s⁻¹ ω := fun ω => by
    unfold mfun lamE MLEJets.Part1Partials.mBeta
    rw [ite_eq_right P.τβ.symm, ite_eq_left rfl, mul_comm]
    congr 3
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
  have hsd : s ^ d = Kd n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd0.ne'
  unfold menvβ
  simp_rw [hm]
  have hint : IntegrableOn (fun ω : E => lamE s⁻¹ ω ^ 2) (closedBall (0 : E) (2 * s)) :=
    integrableOn_lamE_sq (μ := (volume : Measure E)) (inv_pos.2 hs0) _
  calc ∫ ω in ball (0 : E) s, lamE s⁻¹ ω ^ 2 ≤ ∫ ω in closedBall (0 : E) (2 * s), lamE s⁻¹ ω ^ 2 :=
        setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _)
          (Eventually.of_forall ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))))
    _ ≤ intSConst (volume : Measure E) 2 * s ^ d := intLam_ball_le hd hs1
    _ = _ := by rw [hsd]

lemma menvβ_pow_le (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {n : ℕ} {a : Fin q}
    (ha1 : a ≠ P.iτ) (ha2 : a ≠ P.iβ) {l K : ℝ} (hl : 1 ≤ l) (hK : 1 ≤ K)
    (hsK : (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ l * K) :
    P.menvβ Kd γ n a ≤
      l ^ d * ((∫ ω in (closedAnnulus 0 1 : Set E), R1.wP (γ a) ω ^ 2) + bSqP d (γ a) K) := by
  have hm : ∀ ω : E, P.mfun Kd γ n a ω = MLEJets.Bridge.wN (γ a) ‖ω‖ := fun ω => by
    unfold mfun MLEJets.Bridge.wN R1.wP
    rw [ite_eq_right ha1, ite_eq_right ha2, abs_norm]
  unfold menvβ
  simp_rw [hm]
  have hwcont : Continuous fun ω : E => MLEJets.Bridge.wN (γ a) ‖ω‖ ^ 2 := by
    unfold MLEJets.Bridge.wN
    exact ((continuous_const.add continuous_norm.abs).rpow_const fun ω =>
      Or.inl (by have := abs_nonneg ‖ω‖; exact (by linarith : (0 : ℝ) < 1 + |‖ω‖|).ne')).pow 2
  have hint : IntegrableOn (fun ω : E => MLEJets.Bridge.wN (γ a) ‖ω‖ ^ 2) (ball (0 : E) (l * K)) :=
    (hwcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (l * K))).mono_set
      ball_subset_closedBall
  calc ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)), MLEJets.Bridge.wN (γ a) ‖ω‖ ^ 2 ≤
        ∫ ω in ball (0 : E) (l * K), MLEJets.Bridge.wN (γ a) ‖ω‖ ^ 2 :=
        setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _)
          (Eventually.of_forall (ball_subset_ball hsK))
    _ ≤ _ := ball_scale_le_bSqP (hγ a) hl hK

end NlBetaFamily

end MLEJets.NlBeta
