import MLEJets.DesignsPaperF2
import MLEJets.MaternDesignsF

/-!
# `designs_paper_F2` on the Matérn witness

Every hypothesis of `designs_paper_F2` holds for the Matérn family `maternP1` (`d = 4`, unit cube, cube design):
`ass:ellip` (`maternAssEllip`, every `f_u` even), `ass:score`(a)/`ass:regjet` (`maternAssScoreRegjet`, the score
symbols are the log-derivatives of the family, `maternAssUnifCurve` on `|x| ≤ 1`), the Gram proviso
(`maternBoundaryScore`), `DrE` the Fréchet derivative of `f_u/f₀ - 1` (its definition).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean

local notation "E4" => EuclideanSpace ℝ (Fin 4)

set_option maxHeartbeats 1000000 in
/-- **`designs_paper_F2` on the Matérn witness**: (i) `(I_n)_{ττ} = n/2`; (ii) `(I_n)_{JJ}/log n → β²/(64π²)`,
`I^eff/log n → β²/(64π²)`; (iii) for the full model, every `c < 64π²/β²`. -/
theorem designs_matern_F2 {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2) ∧
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 64 * Real.pi ^ 2 / β ^ 2 →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin 2 → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u 0)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  intro C I
  have hβ0 : 0 < β := by linarith
  have hx : ∀ n, Function.Injective (C.x n) := fun n => cubePt_injective (by norm_num) n
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ u _ ω => maternFam_pos hα β u ω
  have hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (maternDrE α β n 0 C.η0 ω) 0 :=
    fun n ω => (maternG_diff hα β ω 0).hasFDerivAt
  have hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω))
      (maternScore α β b ω) (0 : ℝ) := fun n b ω => by
    rw [← maternDrE_zero hα β n C.η0 b ω]
    exact log_hasDerivAt_of_fderiv C hpos (hDrE n ω)
  have hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω := fun n u ω => by
    show maternFam α β u (-ω) = maternFam α β u ω
    simp only [maternFam, maternDens_even]
  have hFd : ∀ n x, |x| ≤ 1 → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single 0 1) C.η0 ω) (maternFd α β x ω) x :=
    fun n x _ ω => (maternFd_hasDerivAt hα β ω x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => maternCurve hα hβ n t ω)
  have hgram := (maternBoundaryScore hα hβ0).gram
  have hD := designs_paper_F2 (d := 4) (by norm_num) 0 C (maternAssEllip hα hβ) (maternAssScoreRegjet hα hβ0)
    (by norm_num) (fun a => by fin_cases a <;> intro hne <;> first | exact absurd rfl hne | norm_num) hgram
    hx hpos hFeven hsD hDrE unitCube_bounded (unitCube_convex.addHaar_frontier volume)
    (by rw [unitCube_volume]; norm_num) (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β)
    one_pos hFd (maternAssUnifCurve hα hβ)
  obtain ⟨hi, -, -, hbd, -, hfull⟩ := hD
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hA0 : (![β ^ 2, 1] : Fin 2 → ℝ) 0 = β ^ 2 := rfl
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * ((![β ^ 2, 1] : Fin 2 → ℝ) 0 *
      Vd 4) / ((4 : ℕ) : ℝ) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  obtain ⟨hb1, hb2⟩ := hbd hdes
  rw [hκ] at hb1 hb2
  exact ⟨hi, hb1, hb2, fun θhat hT θ0 c hc => hfull θhat hT θ0 c (by rw [hκ']; exact hc)⟩

end MLEJets.Part1Lower
