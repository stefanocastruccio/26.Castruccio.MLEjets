import MLEJets.Bridge.P2CNuisNear4_52j

/-!
# The Loewner bracket and the growth bound of the chaos matrix on `P2near(1, L, 4, box) × H`

Step 2 of the proof of `thm:lk-main`(d) (`supp/tool_lik.tex` l.300–316) over a compact nuisance set `H` for the (c)
model: on the near region `P2near(1, L, 4, box)` (which contains the cylinders around the lattice centres) and
uniformly over `η` with `a(η) ∈ [a₋,a₊]`,

* **`affModelK_bracket_near4H_52j`**: `c Σ₀ ≤ Σₙ(u,η) ≤ C Σ₀` ((F1) at `η₀`, `affModelK_hypF1_near`, and the nuisance
  bracket `affModelK_Sig_bracket_eta_52c`);
* **`affModelK_trN2_near4H_52j`** (`d ≤ 3`): `tr Nₙ(u,η)² ≤ C_g(1+‖u‖)²` (`tr N² ≤ c⁻²tr E²`,
  `tr E(u,η)² ≤ 2tr E(u,η₀)² + 2tr(E(u,η) − E(u,η₀))²`, `affL2RepNat_trE_le_near4`, `affModelK_hdiff_core_52j`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The Loewner bracket of `Σₙ(u,η)` against `Σ₀` on `P2near(1, L, 4, box) × H`.** -/
theorem affModelK_bracket_near4H_52j (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (hah : alo ≤ ahi) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ η ∈ H, ∀ x : Fin (K n) → ℝ,
        c * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ∧
          x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ≤ C' * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) := by
  intro Cv
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  obtain ⟨c1, C1, hc1, hF1⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box Δ B) (T0 := B 0) (T2 := B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  set Bb := Wq.data.b (β0 + 1)
  set lo := min (a η0 / ahi) 1 ^ Bb
  set hi := max (a η0 / alo) 1 ^ Bb
  have hahi : 0 < ahi := halo.trans_le hah
  have hlo0 : 0 < lo := Real.rpow_pos_of_pos (lt_min (div_pos (ha η0) hahi) one_pos) _
  have hhi0 : 0 < hi := Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  refine ⟨lo * c1, hi * C1, mul_pos hlo0 hc1, ?_⟩
  filter_upwards [hF1, hLt.eventually_ge_atTop 4] with n hn hLn u hu η hη x
  have hu4 : WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box Δ B) n := ⟨hu.1, lt_of_lt_of_le hu.2 (by norm_num)⟩
  obtain ⟨hlo, hhi, -⟩ := hn _ hu4 η0 rfl
  have heig : ∀ i, c1 ≤ 1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n)
      (R.r n u R.η₀)).eigenvalues i ∧
      1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)).eigenvalues i
        ≤ C1 := fun i =>
    ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
  obtain ⟨a1, a2⟩ := R.sig_bracket_of_eig hW n u heig x
  have hb : Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 u) 1) ≤ Bb := by
    rw [linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n]
    refine Wq.data.mono ?_
    have h2 : |Δ n 1 * u 1| < 4 / L n := hu.2
    have h3 : 4 / L n ≤ 1 := by rw [div_le_one (by linarith)]; exact hLn
    have := (abs_lt.1 (h2.trans_le h3)).2
    show β0 + Δ n 1 * u 1 ≤ β0 + 1
    linarith
  obtain ⟨b1, b2⟩ := affModelK_Sig_bracket_eta_52c a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u η
    halo (haH η hη) hb x
  constructor
  · calc lo * c1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) = lo * (c1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x))) := by ring
      _ ≤ lo * (x ⬝ᵥ (Cv.Sig n u Cv.η₀ *ᵥ x)) := mul_le_mul_of_nonneg_left a1 hlo0.le
      _ ≤ _ := b1
  · calc x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ≤ hi * (x ⬝ᵥ (Cv.Sig n u Cv.η₀ *ᵥ x)) := b2
      _ ≤ hi * (C1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x))) := mul_le_mul_of_nonneg_left a2 hhi0.le
      _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **`tr Nₙ(u,η)² ≤ C_g(1+‖u‖)²` on `P2near(1, L, 4, box) × H`, `d ≤ 3`** (the `(b)` bound of `TailHSBody` over a
nuisance set). -/
theorem affModelK_trN2_near4H_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (hah : alo ≤ ahi) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    (haη0 : alo ≤ a η0 ∧ a η0 ≤ ahi) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ η ∈ H, (Cv.chaosMat n u η * Cv.chaosMat n u η).trace ≤ Cg * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
  intro Cv
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  obtain ⟨c, C', hc, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn B
    halo hah haH
  obtain ⟨Cg0, hCg0, htr⟩ := affL2RepNat_trE_le_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0
    hK hfill w Cn (B := B)
  obtain ⟨Cd, hCd⟩ := affModelK_hdiff_core_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0 w Cn
    (B 0) halo haH haη0
  refine ⟨c⁻¹ ^ 2 * (2 * Cg0 + 2 * |Cd|), by positivity, ?_⟩
  filter_upwards [hbr, htr, hCd] with n hbn htn hCdn u hu η hη
  have hE : (Cv.Ef n u η).IsHermitian := by
    have h := Cv.St_symm n u η
    rw [Cv.St_eq] at h
    have : (Cv.Ef n u η)ᵀ = Cv.Ef n u η := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have hsp : ∀ i, c ≤ 1 + hE.eigenvalues i := fun i =>
    (GaussianLean.eigenvalues_one_add_mem_of_quad' hE (St_quad_bracket_52j Cv n u η (hbn u hu η hη)) i).1
  have hQ : IsOrth (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := ⟨by simp, by simp⟩
  have hS : Cv.St n u η = cj 1 (1 + Cv.Ef n u η) := by
    rw [Cv.St_eq]; simp [cj]
  have h1 := trace_chaosMat_sq_le_gen (C' := Cv) hQ hE hc hsp hS
  refine h1.trans ?_
  -- `hs2 E(u,η) ≤ 2 hs2 E(u,η₀) + 2 hs2 (E(u,η) − E(u,η₀))`
  have hsym : ∀ η', (Cv.Ef n u η')ᵀ = Cv.Ef n u η' := fun η' => by
    have h := Cv.St_symm n u η'
    rw [Cv.St_eq] at h
    have h2 := congrArg (fun X => X - 1) h
    simpa [Matrix.transpose_add] using h2
  have hsplit : Cv.Ef n u η = Cv.Ef n u Cv.η₀ + (Cv.Ef n u η - Cv.Ef n u Cv.η₀) := by abel
  have h2 := hs2_add_le (Cv.Ef n u Cv.η₀) (Cv.Ef n u η - Cv.Ef n u Cv.η₀)
  rw [← hsplit] at h2
  have hdsym : (Cv.Ef n u η - Cv.Ef n u Cv.η₀)ᵀ = Cv.Ef n u η - Cv.Ef n u Cv.η₀ := by
    rw [Matrix.transpose_sub, hsym, hsym]
  rw [hs2_of_symm (hsym Cv.η₀), hs2_of_symm hdsym] at h2
  have e1 := R.trace_sig_sq_eq hW n u
  have e2 := Cv.trace_inv_mul_sub_one_sq_eq_Ef n u Cv.η₀
  have h0 : (Cv.Ef n u Cv.η₀ * Cv.Ef n u Cv.η₀).trace ≤ Cg0 * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
    have := htn (WithLp.toLp 2 u) hu
    exact e2.symm.trans_le (e1.trans_le this)
  have hd : ((Cv.Ef n u η - Cv.Ef n u Cv.η₀) * (Cv.Ef n u η - Cv.Ef n u Cv.η₀)).trace ≤ Cd :=
    hCdn (WithLp.toLp 2 u) (hu.1 0) hu.2 η hη
  have hX : (1 : ℝ) ≤ (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + ‖WithLp.toLp 2 u‖ := by linarith [norm_nonneg (WithLp.toLp 2 u)]
    nlinarith
  have hc2 : 0 ≤ c⁻¹ ^ 2 := by positivity
  calc c⁻¹ ^ 2 * hs2 (Cv.Ef n u η) ≤ c⁻¹ ^ 2 * (2 * (Cg0 * (1 + ‖WithLp.toLp 2 u‖) ^ 2) + 2 * |Cd|) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hc2
        have := le_abs_self Cd
        linarith
    _ ≤ c⁻¹ ^ 2 * (2 * Cg0 + 2 * |Cd|) * (1 + ‖WithLp.toLp 2 u‖) ^ 2 := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc2
        nlinarith [abs_nonneg Cd]
end MLEJets.NlBetaW
