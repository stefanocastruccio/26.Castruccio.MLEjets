import MLEJets.DeriveP23Paper
import MLEJets.GridEnvelopes
import MLEJets.GridEnvelopesCrit

/-!
# Part 3 (grids): structural link for the envelope and symbol atoms; `HypPcEnv`, `HypFold` derived

The named hypotheses `HypPcEnv : AssAB η₀ → AssC1 → envSys` and `HypFold : AssAB η₀ → symb` of
`MLEJets.Skeleton.Part3` are implications between opaque atoms of `P3Grid`. As in Parts 1–2 (`P3IsCovAt`,
`P3RepMatches`, ...), the link `P3GridEnvLink` identifies these atoms with the concrete statements of
`sec:pc-verify` for a spectral density `f` on `ℝ^d` (at `(ϑ₀,η₀)`), its `ϑ`-derivatives `g a` (gradients `g' a`),
mesh `hₙ`, envelope exponents `γ a`, decay `s`, growth exponent `A`:

* `AssAB η₀` gives (B1)–(B2) for `f, g` (`P3DensB`) and the grid regime `hₙ → 0`, `2γ_a ≤ d` (Assumption B:
  `γ_a ∈ [0, d/2]`; round 26a: the boundary `2γ_a = d` included, `tendsto_integral_mEnv_sq_crit`);
* `AssC1` is `∫_{C_h} m_{γ_a}² ≤ C J_{h,aa}` (first part of Assumption C with `M^h_a = m_{γ_a}`);
* `envSys` holds as soon as `(m_{γ_a}, Δ_{h,aa})` is a `GridEnvSys` for every `a` ((e1)–(e4));
* `symb` holds as soon as the folded bounds `P3PcSymbA` (`lem:pc-symb`(a): `f_h ≍ m_s`, `|g_{a,h}| ≤ K m_{γ_a} f_h`,
  `|∇g_{a,h}| ≤ K m_{γ_a} m_1 f_h` off `Λ_h^*`) hold.

Derived: `hypPcEnv_of_link` (`lem:pc-env`, via `pc_env`) and `hypFold_of_link` (`lem:fold`(1)–(2) / `lem:pc-symb`(a),
via `fold_one`, `pcSymb_known`). Restated: `P3_thm_info_env`, `P3_thm_lan_paper_env`, `P3_thm_nuislan_paper_env`,
`P3_thm_mle_paper_env`, `P3_thm_grid_b_paper_env`, `P3_thm_grid_d_paper_env`: `hfold`, `henv` replaced by the link.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {d q : ℕ}

/-- (B1)–(B2) for the density `f` and its derivatives `g a` (`|g_a| ≤ A w_{γ_a} f`, `|∇g_a| ≤ A w_{γ_a} w_1 f`),
`f ≍ (1+|η|)^{-s}`, `s > d`. -/
def P3DensB (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (γ : Fin q → ℝ) (s : ℝ) : Prop :=
  ∃ c C A : ℝ, 0 < c ∧ 0 ≤ A ∧ (d : ℝ) < s ∧ (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) ∧
    (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) ∧ ∀ a, (∀ η, η ≠ 0 → HasFDerivAt (g a) (g' a η) η) ∧
      (∀ η, |g a η| ≤ A * wEnv (γ a) η * f η) ∧ ∀ η, η ≠ 0 → ‖g' a η‖ ≤ A * wEnv (γ a) η * wEnv 1 η * f η

/-- `lem:pc-symb`(a), folded form, uniformly in `n` and `a`, at every `ω ∉ Λ_{hₙ}^*`. -/
def P3PcSymbA (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (γ : Fin q → ℝ) (s : ℝ) : Prop :=
  ∃ c C K : ℝ, 0 < c ∧ ∀ n a, ∀ ω ∉ dualLattice (h n),
    c * mEnv (h n) s ω ≤ foldSum (h n) f ω ∧ foldSum (h n) f ω ≤ C * mEnv (h n) s ω ∧
    HasFDerivAt (foldSum (h n) (g a)) (∑' k : Fin d → ℤ, g' a (ω + (2 * π / h n) • intVec k)) ω ∧
    |foldSum (h n) (g a) ω| ≤ K * mEnv (h n) (γ a) ω * foldSum (h n) f ω ∧
    ‖∑' k : Fin d → ℤ, g' a (ω + (2 * π / h n) • intVec k)‖ ≤
      K * mEnv (h n) (γ a) ω * mEnv (h n) 1 ω * foldSum (h n) f ω

/-- **Structural link** of the Part 3 grid atoms `AssAB η₀`, `AssC1`, `envSys`, `symb` with the concrete
objects of `sec:pc-verify`. -/
structure P3GridEnvLink {r : ℕ} {M : P3Model q r} (G : P3Grid M) (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (g : Fin q → (Fin d → ℝ) → ℝ) (g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (γ : Fin q → ℝ) (s A : ℝ) : Prop where
  hd : 1 ≤ d
  hγ : ∀ a, 0 ≤ γ a
  hγA : ∀ a, γ a ≤ A
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  /-- Assumptions A–B: grid regime `hₙ → 0`, `2γ_a ≤ d` -/
  regime : G.AssAB M.η0 → Tendsto h atTop (𝓝 0) ∧ ∀ a, 2 * γ a ≤ d
  /-- Assumptions A–B: (B1)–(B2) for `f` and `∂_a f` -/
  dens : G.AssAB M.η0 → P3DensB f g g' γ s
  /-- `AssC1` is `∫_{C_h} (M^h_a)² ≤ C J_{h,aa}` with `M^h_a = m_{γ_a}` -/
  assC1 : G.AssC1 → ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 ≤ C * G.Jw n 0 M.η0 a a
  /-- `envSys` is (e1)–(e4) for `(m_{γ_a}, Δ_{h,aa})` -/
  envSys : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) → G.envSys
  /-- `symb` is `lem:pc-symb`(a) in folded form -/
  symb : P3PcSymbA h f g g' γ s → G.symb

/-- `∫_{C_h} m_γ² → ∞` when `hₙ → 0` and `2γ < d` (power growth). -/
lemma tendsto_integral_mEnv_sq_lt (hd : 1 ≤ d) {h : ℕ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < d)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2) atTop atTop := by
  have hp := pi_pos
  set c : ℝ := π ^ d / ((1 + π) ^ γ) ^ 2
  have hc : 0 < c := by positivity
  have hL : ∀ n, c * h n ^ (-((d : ℝ) - 2 * γ)) = (h n ^ γ / (1 + π) ^ γ) ^ 2 * (π / h n) ^ d := by
    intro n
    have hn := hh n
    rw [neg_sub, rpow_sub hn, div_pow, div_pow, ← rpow_natCast (h n) d, ← rpow_natCast (h n ^ γ) 2,
      ← rpow_mul hn.le]
    simp only [c, Nat.cast_ofNat]
    rw [mul_comm γ 2]
    field_simp
  have hw : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
  have hT := ((tendsto_rpow_neg_nhdsGT_zero (by linarith : -((d:ℝ) - 2 * γ) < 0)).comp hw).const_mul_atTop hc
  refine tendsto_atTop_mono (fun n => ?_) hT
  simp only [Function.comp]
  rw [hL n]
  exact integral_mEnv_sq_lower hd (hh n) (hh1 n) hγ

/-- `∫_{C_h} m_γ² → ∞` when `hₙ → 0` and `2γ ≤ d` (power growth for `2γ < d`, logarithmic growth at the boundary
`2γ = d`, `tendsto_integral_mEnv_sq_crit`). -/
lemma tendsto_integral_mEnv_sq (hd : 1 ≤ d) {h : ℕ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2) atTop atTop := by
  rcases hγd.lt_or_eq with hlt | heq
  · exact tendsto_integral_mEnv_sq_lt hd hγ hlt hh hh1 h0
  · exact tendsto_integral_mEnv_sq_crit hd heq hh hh1 h0

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A : ℝ}

/-- **`lem:pc-env`** under the link: `HypPcEnv` is derived (with the norming `Δ_h = diag(J_h)^{-1/2}`). -/
theorem hypPcEnv_of_link (L : P3GridEnvLink G h f g g' γ s A) (hnorm : G.normJ) : G.HypPcEnv := by
  intro hA hC1
  apply L.envSys
  intro a
  obtain ⟨h0, hγd⟩ := L.regime hA
  obtain ⟨C, hC⟩ := L.assC1 hC1
  refine pc_env L.hd (L.hγ a) (L.hγA a) L.hh L.hh1 (fun n => ?_) (C := C) (fun n => ?_)
    (tendsto_integral_mEnv_sq L.hd (L.hγ a) (hγd a) L.hh L.hh1 h0)
  · obtain ⟨hJ, hΔ⟩ := hnorm n a
    rw [hΔ]; exact rpow_pos_of_pos hJ _
  · obtain ⟨hJ, hΔ⟩ := hnorm n a
    rw [hΔ]
    have : ((G.Jw n 0 M.η0 a a) ^ (-(1:ℝ)/2)) ^ 2 = (G.Jw n 0 M.η0 a a)⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul hJ.le]; norm_num; exact rpow_neg_one _
    rw [this, inv_mul_le_iff₀ hJ, mul_comm]
    exact hC n a

/-- **`lem:fold`(1)–(2) / `lem:pc-symb`(a)** under the link: `HypFold` is derived. -/
theorem hypFold_of_link (L : P3GridEnvLink G h f g g' γ s A) : G.HypFold := by
  intro hA
  apply L.symb
  obtain ⟨c, C, A', hc, hA', hs, hlo, hhi, hg⟩ := L.dens hA
  refine ⟨c, foldOneConst C s d, A' * (foldOneConst C s d / c), hc, fun n a ω hω => ?_⟩
  obtain ⟨hgd, hgf, hg'f⟩ := hg a
  obtain ⟨hl, hu⟩ := fold_one hc hlo hhi hs (L.hh n) (L.hh1 n) ω
  obtain ⟨-, hD, hv, hgr⟩ := pcSymb_known hc hc hlo hhi hlo hhi hs (L.hγ a) (L.hh n) (L.hh1 n) hA' hgd hgf hg'f hω
  exact ⟨hl, hu, hD, by simpa only [mul_assoc] using hv, by simpa only [mul_assoc] using hgr⟩

/-! ### Restated Part 3 theorems: `HypFold`, `HypPcEnv` replaced by the link -/

open P3Model P3Grid

/-- **`thm:info`** with `HypFold`, `HypPcEnv` derived from the link. -/
theorem P3_thm_info_env (L : P3GridEnvLink G h f g g' γ s A) (hinfo : G.HypPcInfo)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) :
    Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0)) atTop (𝓝 0) :=
  P3_thm_info G (hypFold_of_link L) (hypPcEnv_of_link L hnorm) hinfo hnorm hA hC1

variable {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:lan`** from the paper's hypotheses: as `P3_thm_lan_paper`, with `HypFold`, `HypPcEnv` derived from
the link `P3GridEnvLink`. -/
theorem P3_thm_lan_paper_env (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) :=
  P3_thm_lan_paper hc h0 G nobs Γ (hypFold_of_link L) (hypPcEnv_of_link L hnorm) hinfo hloc hnorm hA hC1 hC2

/-- **`thm:nuislan`** from the paper's hypotheses, `HypFold`, `HypPcEnv` derived from the link. -/
theorem P3_thm_nuislan_paper_env (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  P3_thm_nuislan_paper hc h0 G nobs Γ hM hac (hypFold_of_link L) (hypPcEnv_of_link L hnorm) hinfo hloc hnorm
    hA hC1 hC2 H hH hnv hwn

/-- **`thm:mle`** from the paper's hypotheses, `HypFold`, `HypPcEnv` derived from the link. -/
theorem P3_thm_mle_paper_env (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hpcK : ∀ U, G.HypPcK U) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) :=
  P3_thm_mle_paper hc h0 G nobs Γ hM hAM Ac hAinj hk hLreml (hypFold_of_link L) (hypPcEnv_of_link L hnorm)
    hinfo hloc hglob hpcK hnorm hA hC1 hC2 hAu calU U hP hD

/-- **`thm:grid`(b)** from the paper's hypotheses, `HypFold`, `HypPcEnv` derived from the link. -/
theorem P3_thm_grid_b_paper_env (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H) (hpcK : G.HypPcK U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) :=
  P3_thm_grid_b_paper hc h0 G nobs Γ hM hac hAM (hypFold_of_link L) (hypPcEnv_of_link L hnorm) hinfo hloc
    hnorm hA hC1 hC2 hAu calU U H hP hglob hpcK hH hD

/-- **`thm:grid`(d)** from the paper's hypotheses, `HypFold`, `HypPcEnv` derived from the link. -/
theorem P3_thm_grid_d_paper_env (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_grid_d_paper hc h0 G nobs Γ hM hac (hypFold_of_link L) (hypPcEnv_of_link L hnorm) hinfo hloc hnorm
    hA hC1 hC2 H hH hη₀H hnv hwn ηs hηs calU hconv hballs hunif ut hpilot Ihat hIh T hT

end MLEJets.Bridge
