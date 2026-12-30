import MLEJets.Bridge.ConvolutionFull_56n
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets MLEJets.Bridge GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b
/-- E, F and the log-scale structure alone give `AssHS` with no nuisance (`r = 0`). -/
theorem assHS_zero {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    AssHS (r := 0) (fun _ => L) x₀ U γ Set.univ Set.univ 0 (d / 2 + 1) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  H_compact := (Set.subsingleton_univ (α := P3Vec 0)).finite.isCompact
  H_sub := le_rfl
  η0_mem := Set.mem_univ _
  γ'_gt := by linarith
  CN_nonneg := le_rfl
  C2 ω := (hF.smooth ω).comp contDiff_fst.contDiffOn fun z hz => hz.1
  hasDeriv_L _ _ _ _ _ := hasFDerivAt_const _ _
  hasDeriv_pd _ _ _ _ _ _ := hasFDerivAt_const _ _
  bd_L _ _ _ _ _ := by simp
  bd_tau _ _ _ _ _ := by simp
  bd_th _ _ _ _ _ _ := by simp
  bd_be _ _ _ _ _ := by simp
  E _ _ := hE
  F _ _ := hF
  logScale _ _ := hLS
/-- convolution half of `cor:boundsS`, hypotheses of `P3_thm_lanS` -/
example {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0)) :=
  fun Dd => convolution_unknown (Dd := Dd) (assHS_zero hE hF hLS) hU hUc hx₀ hd N h m hh hh1 hm htend
