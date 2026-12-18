import MLEJets.Bridge.ConcreteLinks
import MLEJets.DeriveMeanE
import AsymptoticStats.LogDetLoewner
import AsymptoticStats.ContrastTraces
import GaussianLean.Matrices.QuadFormBounds

/-!
# `thm:lk-main`(e) on the concrete Gaussian experiment: admissibility of the profile correction derived

`MLEJets.MeanE.MeanData.likThmMean_paper` proves `thm:lk-main`(e) (Gaussian data with an unknown mean: every REML and
every profile maximizer satisfies `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` under every `Pξ`) from the structural links and one
extra hypothesis `hdadm`: the profile correction
`Dprₙ(u,η) = ½ log det(MᵀΣₙ(u,η)⁻¹M) - ½ log det(MᵀΣₙ(0,η₀)⁻¹M)` is admissible (`DAdm`) on `Uₙ × H` whenever the
skeleton's hypotheses `AllHyp` hold. The paper (`sec:lk-proofe`) derives this from (F1) and (F2):
`|Dpr| ≤ (r₀/2)max(log C₁, log 1/c₁)` and `|∂ᵤDpr| ≤ C r₀ σ(∂R) → 0`. Here it is derived, so that only the
paper's hypotheses remain.

## The argument

* (`AsymptoticStats.log_det_congr_inv_sub_mem`, general) A Loewner bracket `a Σ' ≤ Σ ≤ b Σ'` gives
  `r₀ log(1/b) ≤ log det(MᵀΣ⁻¹M) - log det(MᵀΣ'⁻¹M) ≤ r₀ log(1/a)`.
* Bound: in whitened coordinates `xᵀΣ_{u,η}x = yᵀ(I + E_{u,η})y`, `y = Vᵀx`, and `xᵀΣ₀x = yᵀy`; (F1) (spectrum of
  `I + E` in `[c₁, C₁]` on `𝒰ₙ × H`) is the bracket with `a = c₁`, `b = C₁`, so `|Dpr| ≤ r₀(|log c₁| + |log C₁|)/2`
  on `Uₙ × H` (`Uₙ ⊆ Uₙ⁺ ⊆ 𝒰ₙ`).
* Lipschitz: `|yᵀ(E_u - E_v)y| ≤ q ε ‖u - v‖ yᵀy` on `{‖u‖ ≤ T}` by the mean value inequality, the `u`-derivatives
  of `yᵀE_u y = ∑ⱼ r_u(j)(Φy)ⱼ²` being `yᵀΦᵀdiag(∂_{u_a}r)Φy`, bounded by `σ(∂_{u_a}R) yᵀy ≤ ε yᵀy` ((F2), (E)).
  With (F1) this is the bracket `(1 - t)Σ_v ≤ Σ_u ≤ (1 + t)Σ_v`, `t = qε‖u - v‖/c₁`, so
  `|Dpr(u) - Dpr(v)| ≤ r₀ t`.
* `DAdm` asks for the bound at *every* `n`, while (F1) holds for large `n` only. The skeleton conclusion depends on
  the maximizers through limits only, so it suffices that an admissible `D'` agree with `Dpr` for large `n`
  (`likThmMean_of_contrastHyp_ev`, the variant of `likThmMean_of_contrastHyp` with this weaker input).

## Main results

* `likThmMean_of_contrastHyp_ev`, `MeanData.likThmMean0_gaussian_ev`: the existing reductions with `hdadm` replaced
  by "an admissible `D'` equal to `Dpr` for large `n`";
* `MeanData.dAdm_Dpr_ev`: that input from (F1), (F2), (E) in finite form (deterministic);
* `MeanData.likThmMean_concrete`: `thm:lk-main`(e) on the concrete experiment `C.toExper` (`C = D.C`), from the sets
  (P) and the paper's hypotheses in finite form (`FinHyps`) only;
* `MeanData.likThm_full_concrete`: `thm:lk-main` (a)–(f) assembled (`likThm_concrete` and the above).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge
open AsymptoticStats (UnifQuadApproxOn abs_le_of_log_bracket)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*}

/-! ### The skeleton reduction with an eventually admissible profile correction -/

section Skeleton

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:lk-main`(e) from the residual hypotheses, with `Dpr` only eventually admissible**: as
`likThmMean_of_contrastHyp`, with the field `dadm` replaced by: under `AllHyp`, some admissible `D'` equals `Dpr` for
all large `n` (a maximizer selection of `LA + Dpr` is then one of `LA + D'`, `MaxSel` being a limit). -/
theorem likThmMean_of_contrastHyp_ev {E : Exper Ω q N} {R : Rep q N d} {r₀ : ℕ} {X : MeanExt Ω q N r₀}
    {ZA : ∀ n, Ω n → (Fin q → ℝ)} {ΓA : ℕ → Matrix (Fin q) (Fin q) ℝ} {Dpr : ℕ → (Fin q → ℝ) → N → ℝ}
    (prof : ∀ n u η ω, X.Lpr n u η ω = X.LA n u η ω + Dpr n u η)
    (dadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = Dpr n)
    (d3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
      UnifQuadApproxOn (fun n => X.Pξ n ξ) (fun n u η ω => X.LA n u η ω - X.LA n 0 η ω) ZA ΓA H₁)
    (scoreBdd : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
      AsymptoticStats.BddP (fun n => X.Pξ n ξ) (fun n ω => ‖ZA n ω‖))
    (rate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
      ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => X.LA n u η ω + D n u η) (fun n => X.Pξ n ξ) U H₁ S →
        AsymptoticStats.BddP (fun n => X.Pξ n ξ) (fun n ω => ‖(S n ω).1‖))
    (symm : ∀ᶠ n in atTop, (ΓA n).IsSymm)
    (info : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ i j, Tendsto (fun n => ΓA n i j - E.Γ n E.η₀ i j) atTop (𝓝 0))
    (score : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
      AsymptoticStats.ConvP (fun n => X.Pξ n ξ) (fun n ω => ‖ZA n ω - E.Z n E.η₀ (X.noise n ξ ω)‖)) :
    LikThmMeanCentred E R X := by
  refine ⟨fun U 𝒰 H H₁ hAll ξ G hG S hS => ?_⟩
  have hP := hAll.1
  have hH₁ : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hU := hP.2.2.1
  have hEig : EigBdd (fun n => E.Γ n E.η₀) := hAll.2.2.2.2.1.1
  have key : ∀ D, DAdm D U H → MaxSel (fun n u η ω => X.LA n u η ω + D n u η) (fun n => X.Pξ n ξ) U H₁ S →
      ConvP (fun n => X.Pξ n ξ)
        (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (X.noise n ξ ω)‖) := fun D hD hS' =>
    expand_of_contrast (Z := fun n ω => E.Z n E.η₀ (X.noise n ξ ω)) E.η₀ hH₁ hU hD hS' (d3 U 𝒰 H H₁ hAll ξ)
      (scoreBdd U 𝒰 H H₁ hAll ξ) (rate U 𝒰 H H₁ hAll ξ D hD S hS') symm hEig (info U 𝒰 H H₁ hAll)
      (score U 𝒰 H H₁ hAll ξ)
  rcases hG with rfl | hG
  · exact key _ (dAdm_zero U H) (by simpa using hS)
  · rw [Set.mem_singleton_iff] at hG
    subst hG
    obtain ⟨D', hD', hev⟩ := dadm U 𝒰 H H₁ hAll
    refine key D' hD' ?_
    unfold MaxSel at hS ⊢
    refine hS.congr' ?_
    filter_upwards [hev] with n hn
    simp only [hn, prof]

end Skeleton

/-! ### Admissibility of the profile correction from (F1), (F2), (E) -/

section Deterministic

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

/-- `xᵀ(Φᵀdiag(g)Φ)x = ∑ⱼ gⱼ(Φx)ⱼ²`. -/
lemma quad_symMat {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ symMat Φ g *ᵥ x = ∑ j, g j * (Φ *ᵥ x) j ^ 2 := by
  rw [symMat, AsymptoticStats.dotProduct_congr_rect]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Whitened quadratic forms: `xᵀΣ_{u,η}x = (Wᵀx)ᵀ(I + Φᵀdiag(r_{u,η})Φ)(Wᵀx)` when `W` whitens `Σ` with
representation `F`. -/
lemma FinRep.quad_whiten {F : FinRep q N m} {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensCov Sig W) (n : ℕ) (u : Fin q → ℝ) (η : N)
    (x : Fin (m n) → ℝ) :
    x ⬝ᵥ Sig n u η *ᵥ x = ((W n)ᵀ *ᵥ x) ⬝ᵥ (1 + symMat (F.Φ n) (F.r n u η)) *ᵥ ((W n)ᵀ *ᵥ x) := by
  have hWW : W n * (W n)⁻¹ = 1 := mul_nonsing_inv _ (hW n).1
  have e : Sig n u η = W n * (1 + symMat (F.Φ n) (F.r n u η)) * (W n)ᵀ := by
    rw [← (hW n).2.2 u η]
    have h1 : ((W n)⁻¹)ᵀ * (W n)ᵀ = 1 := by rw [← transpose_mul, hWW, transpose_one]
    calc Sig n u η = (W n * (W n)⁻¹) * Sig n u η * (((W n)⁻¹)ᵀ * (W n)ᵀ) := by
          rw [hWW, h1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 := AsymptoticStats.dotProduct_congr_rect (W n)ᵀ (1 + symMat (F.Φ n) (F.r n u η)) x
  rw [transpose_transpose] at h2
  rw [e, h2]

/-- **The quadratic form of `E_{u,η}` is Lipschitz in `u` on balls, with constant `q ε yᵀy`**, when `r` has
`u`-derivatives on the ball ((E)) and `σ(∂_{u_a}R_{w,η}) ≤ ε` there ((F2)); mean value inequality. -/
lemma FinRep.abs_quad_symMat_sub_le (F : FinRep q N m) {n : ℕ} {T ε : ℝ} {η : N} (hε : 0 ≤ ε)
    (hE : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, F.Ept n w η)
    (h2 : ∀ w : Fin q → ℝ, ‖w‖ ≤ T → ∀ a, sig (F.Φ n) (F.dr n a w η) ≤ ε)
    {u v : Fin q → ℝ} (hu : ‖u‖ ≤ T) (hv : ‖v‖ ≤ T) (x : Fin (m n) → ℝ) :
    |x ⬝ᵥ symMat (F.Φ n) (F.r n u η) *ᵥ x - x ⬝ᵥ symMat (F.Φ n) (F.r n v η) *ᵥ x| ≤
      q * ε * (x ⬝ᵥ x) * ‖u - v‖ := by
  set y := F.Φ n *ᵥ x
  set f : (Fin q → ℝ) → ℝ := fun w => ∑ j, F.r n w η j * y j ^ 2
  set f' : (Fin q → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ) := fun w => ∑ j, (y j ^ 2) • F.Dr n w η j
  have hxx := GaussianLean.dotProduct_self_nonneg' x
  have hf : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T,
      HasFDerivWithinAt f (f' w) (Metric.closedBall 0 T) w := fun w hw =>
    (HasFDerivAt.fun_sum fun j _ => ((hE w hw j).1).mul_const (y j ^ 2)).hasFDerivWithinAt
  have hb : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ‖f' w‖ ≤ q * ε * (x ⬝ᵥ x) := by
    intro w hw
    have hw' : ‖w‖ ≤ T := mem_closedBall_zero_iff.1 hw
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hca : ∀ a, |f' w (Pi.single a 1)| ≤ ε * (x ⬝ᵥ x) := fun a => by
      have e : f' w (Pi.single a 1) = x ⬝ᵥ symMat (F.Φ n) (F.dr n a w η) *ᵥ x := by
        rw [quad_symMat]
        simp only [f', FinRep.dr, sum_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [y, mul_comm]
      rw [e]
      refine (GaussianLean.abs_dotProduct_mulVec_le_opNorm _ x).trans ?_
      exact mul_le_mul_of_nonneg_right ((norm_symMat_le_sig _ (F.Φ_iso n) _).trans (h2 w hw' a)) hxx
    rw [clm_apply_eq_sum (f' w) h, Real.norm_eq_abs]
    calc |∑ a, h a * f' w (Pi.single a 1)| ≤ ∑ a, |h a| * |f' w (Pi.single a 1)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun a _ => abs_mul _ _
      _ ≤ ∑ _a : Fin q, ‖h‖ * (ε * (x ⬝ᵥ x)) := Finset.sum_le_sum fun a _ =>
          mul_le_mul (by simpa using norm_le_pi_norm h a) (hca a) (abs_nonneg _) (norm_nonneg _)
      _ = q * ε * (x ⬝ᵥ x) * ‖h‖ := by simp [Finset.sum_const]; ring
  have hmv := (convex_closedBall (0 : Fin q → ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb
    (mem_closedBall_zero_iff.2 hv) (mem_closedBall_zero_iff.2 hu)
  have hfe : ∀ w, x ⬝ᵥ symMat (F.Φ n) (F.r n w η) *ᵥ x = f w := fun w => quad_symMat _ _ _
  rw [hfe, hfe, ← Real.norm_eq_abs]
  exact hmv

namespace MeanData

variable {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **The profile correction is admissible for large `n`** (`sec:lk-proofe`), from (F1) (spectrum of `I + E` in
`[c₁, C₁]` on `𝒰ₙ × H`), (F2) on `H`, (E) on `𝒰ₙ × H`, the balls `{‖u‖ ≤ T}` eventually in `𝒰ₙ`, and `Uₙ ⊆ 𝒰ₙ` for
large `n`: some `D'` is admissible on `Uₙ × H` (`DAdm`) and equals `Dpr` for large `n`. -/
theorem dAdm_Dpr_ev {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov D.C.Sig V) (hη : F.η₀ = D.C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hS : F.SpecOn 𝒰 H c₁ C₁) (h2 : F.HF2 H) (hE : F.HE 𝒰 H)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  -- quadratic-form brackets from (F1)
  have hq1 : ∀ n, (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
        1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C₁) →
      ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
        c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (1 + symMat (F.Φ n) (F.r n u η)) *ᵥ y ∧
          y ⬝ᵥ (1 + symMat (F.Φ n) (F.r n u η)) *ᵥ y ≤ C₁ * (y ⬝ᵥ y) := fun n hn u hu η hη y =>
    AsymptoticStats.quad_one_add_mem_of_eigenvalues _ (hn u hu η hη) y
  have hq0 : ∀ n (x : Fin (m n) → ℝ), x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x = ((V n)ᵀ *ᵥ x) ⬝ᵥ ((V n)ᵀ *ᵥ x) := by
    intro n x
    rw [← hη, FinRep.quad_whiten hW n 0 F.η₀ x]
    have : F.r n 0 F.η₀ = 0 := funext (F.r_zero n)
    rw [this, symMat_zero, add_zero, one_mulVec]
  have hadd : ∀ n u η (y : Fin (m n) → ℝ), y ⬝ᵥ (1 + symMat (F.Φ n) (F.r n u η)) *ᵥ y =
      y ⬝ᵥ y + y ⬝ᵥ symMat (F.Φ n) (F.r n u η) *ᵥ y := fun n u η y => by
    rw [add_mulVec, one_mulVec, dotProduct_add]
  -- the bound
  set b := max C₁ c₁
  have hb : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set Cb := (r₀ : ℝ) * (|Real.log c₁| + |Real.log b|) / 2
  have hbound : ∀ n, (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
        1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C₁) →
      ∀ u ∈ 𝒰 n, ∀ η ∈ H, |D.Dpr n u η| ≤ Cb := by
    intro n hn u hu η hη
    have hbr : ∀ x : Fin (m n) → ℝ, c₁ * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ b * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) := fun x => by
      rw [hq0, FinRep.quad_whiten hW n u η x]
      obtain ⟨l, r⟩ := hq1 n hn u hu η hη ((V n)ᵀ *ᵥ x)
      exact ⟨l, r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (GaussianLean.dotProduct_self_nonneg' _))⟩
    obtain ⟨l, r⟩ := AsymptoticStats.log_det_congr_inv_sub_mem (D.C.Sig_pd n u η) (D.C.Sig_pd n 0 D.C.η₀) hc₁ hb
      hbr (D.M_inj n)
    rw [Real.log_inv] at l r
    have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left (neg_le_neg (le_abs_self (Real.log b))) hr
    have e2 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c₁)) hr
    have e3 := mul_nonneg hr (abs_nonneg (Real.log c₁))
    have e4 := mul_nonneg hr (abs_nonneg (Real.log b))
    have hCb : Cb = (r₀ : ℝ) * (|Real.log c₁| + |Real.log b|) / 2 := rfl
    unfold Dpr
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hS.and hU)
  classical
  refine ⟨fun n => if N₀ ≤ n then D.Dpr n else fun _ _ => 0, ⟨⟨Cb, fun n u hu η hη => ?_⟩, ?_⟩, ?_⟩
  · by_cases hn : N₀ ≤ n
    · simp only [hn, ↓reduceIte]
      exact hbound n (hN₀ n hn).1 u ((hN₀ n hn).2 hu) η hη
    · simp only [hn, ↓reduceIte, abs_zero]
      positivity
  · intro T ε₀ hε₀
    set T' := max T 0
    have hT' : 0 ≤ T' := le_max_right _ _
    set ε := min (c₁ / (4 * (q * T' + 1))) (ε₀ * c₁ / (r₀ * q + 1))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hε1 : ε ≤ c₁ / (4 * (q * T' + 1)) := min_le_left _ _
    have hε2 : ε ≤ ε₀ * c₁ / (r₀ * q + 1) := min_le_right _ _
    filter_upwards [eventually_ge_atTop N₀, h2 T' ε hε, hball T', hE, hS] with n hn h2n hbn hEn hSn
    intro u v hu hv η hη
    simp only [hn, ↓reduceIte]
    have hu' : ‖u‖ ≤ T' := hu.trans (le_max_left _ _)
    have hv' : ‖v‖ ≤ T' := hv.trans (le_max_left _ _)
    have hvU : v ∈ 𝒰 n := hbn (mem_closedBall_zero_iff.2 hv')
    set t := q * ε * ‖u - v‖ / c₁
    have hduv : ‖u - v‖ ≤ 2 * T' := (norm_sub_le _ _).trans (by linarith)
    have ht0 : 0 ≤ t := by positivity
    have hqε : (q : ℝ) * ε * (2 * T') ≤ c₁ / 2 := by
      have h4 : (q : ℝ) * T' * ε ≤ (q * T' + 1) * ε := by nlinarith
      have h5 : (q * T' + 1) * ε ≤ c₁ / 4 := by
        rw [le_div_iff₀ (by positivity)] at hε1; nlinarith
      nlinarith
    have ht2 : t ≤ 1 / 2 := by
      rw [div_le_iff₀ hc₁]
      have : (q : ℝ) * ε * ‖u - v‖ ≤ q * ε * (2 * T') := by gcongr
      linarith
    have hbr : ∀ x : Fin (m n) → ℝ, (1 - t) * (x ⬝ᵥ D.C.Sig n v η *ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ (1 + t) * (x ⬝ᵥ D.C.Sig n v η *ᵥ x) := fun x => by
      rw [FinRep.quad_whiten hW n u η x, FinRep.quad_whiten hW n v η x]
      set y := (V n)ᵀ *ᵥ x
      have hl := FinRep.abs_quad_symMat_sub_le F (n := n) (T := T') (ε := ε) (η := η) hε.le
        (fun w hw => hEn w (hbn hw) η hη) (fun w hw a => h2n w hw η hη a) hu' hv' y
      have hP := (hq1 n hSn v hvU η hη y).1
      rw [hadd, hadd] at *
      have hyy := GaussianLean.dotProduct_self_nonneg' y
      have key : (q : ℝ) * ε * (y ⬝ᵥ y) * ‖u - v‖ ≤ t * (y ⬝ᵥ y + y ⬝ᵥ symMat (F.Φ n) (F.r n v η) *ᵥ y) := by
        have : (q : ℝ) * ε * (y ⬝ᵥ y) * ‖u - v‖ = t * (c₁ * (y ⬝ᵥ y)) := by
          simp only [t]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_left hP ht0
      rw [abs_le] at hl
      constructor <;> nlinarith
    obtain ⟨l, r⟩ := AsymptoticStats.log_det_congr_inv_sub_mem (D.C.Sig_pd n u η) (D.C.Sig_pd n v η)
      (by linarith) (by linarith) hbr (D.M_inj n)
    have hΔ := abs_le_of_log_bracket (Nat.cast_nonneg r₀) ht0 ht2 l r
    have e : D.Dpr n u η - D.Dpr n v η = (1 / 2) *
        (Real.log ((D.Mx n)ᵀ * (D.C.Sig n u η)⁻¹ * D.Mx n).det -
          Real.log ((D.Mx n)ᵀ * (D.C.Sig n v η)⁻¹ * D.Mx n).det) := by
      unfold Dpr; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hfin : (r₀ : ℝ) * t ≤ ε₀ * ‖u - v‖ := by
      have h6 : (r₀ : ℝ) * q * ε ≤ ε₀ * c₁ := by
        rw [le_div_iff₀ (by positivity)] at hε2
        nlinarith [Nat.cast_nonneg (α := ℝ) r₀, Nat.cast_nonneg (α := ℝ) q]
      simp only [t]
      rw [mul_div_assoc', div_le_iff₀ hc₁]
      have := mul_le_mul_of_nonneg_right h6 (norm_nonneg (u - v))
      nlinarith
    nlinarith
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [hn, ↓reduceIte]

end MeanData

end Deterministic

/-! ### `thm:lk-main`(e) at `ξ = 0`, with the eventual admissibility input -/

namespace MeanData

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)

/-- `likThmMean0_gaussian` with `hdadm` replaced by an admissible `D'` equal to `Dpr` for large `n`. -/
theorem likThmMean0_gaussian_ev (E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (hd3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (hrate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n 0) U H₁ S →
        AsymptoticStats.BddP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1‖))
    (hinfo : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∀ i j, Tendsto (fun n => D.contrastCov.info n D.contrastCov.η₀ i j - E.Γ n E.η₀ i j) atTop (𝓝 0))
    (hscore : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      AsymptoticStats.ConvP (fun n => D.Pξ n 0)
        (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - E.Z n E.η₀ y‖))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n) :
    LikThmMeanCentred E R D.meanExt0 := by
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n 0) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n 0).map (D.contr n) := funext fun n => (D.law_contrast n 0).symm
  refine likThmMean_of_contrastHyp_ev (X := D.meanExt0)
    (ZA := fun n y => D.contrastCov.score n D.contrastCov.η₀ (D.contr n y))
    (ΓA := fun n => D.contrastCov.info n D.contrastCov.η₀) (Dpr := D.Dpr) D.Lpr_eq hdadm ?_ ?_
      (fun U 𝒰 H H₁ hAll _ => hrate U 𝒰 H H₁ hAll) (Eventually.of_forall fun n => D.info_symm n) hinfo
      (fun U 𝒰 H H₁ hAll _ => hscore U 𝒰 H H₁ hAll)
  · intro U 𝒰 H H₁ hAll _
    have h := hd3 U 𝒰 H H₁ hAll
    rw [hlaw] at h
    exact h.comp_of_map hmeas
  · intro U 𝒰 H H₁ hAll _
    have hEig := eigBdd_of_tendsto_sub hAll.2.2.2.2.1.1 (hinfo U 𝒰 H H₁ hAll)
    obtain ⟨c, K, _, hev⟩ := hEig
    have h := bddP_score_of_cov (X := D.contrastCov.toExper) D.contrastCov.isCovExper_toExper (K := K)
      (hev.mono fun n hn x => (hn x).2)
    have h' : AsymptoticStats.BddP (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n w => ‖D.contrastCov.score n D.contrastCov.η₀ w‖) := h
    rw [hlaw] at h'
    exact h'.comp_of_map hmeas

/-! ### The concrete theorems -/

section Concrete

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **The admissibility input from the skeleton hypotheses of the construction** `F.toRep D.C 𝒰 H`: for any sets
`U', 𝒰', H', H₁'` with `AllHyp`, (F1), (F2), (E) of the construction on `𝒰'ₙ × H'` are the finite forms, and (P) gives
the balls and `U'ₙ ⊆ U'ₙ⁺ ⊆ 𝒰'ₙ`, so `dAdm_Dpr_ev` applies. -/
theorem dAdm_Dpr_toRep (h0 : PaperHyp0 D.C F V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    {U' 𝒰' : ℕ → Set (Fin q → ℝ)} {H' H₁' : Set N} (hAll : AllHyp D.C.toExper (F.toRep D.C 𝒰 H) U' 𝒰' H' H₁') :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U' H' ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, hF2, -, -, -, hE, -⟩ := hAll
  exact D.dAdm_Dpr_ev h0.whitens h0.η₀_eq hc₁ hF1 hF2 hE hP.2.1
    (hP.2.2.2.1.mono fun n hn => (GaussianLean.Skeleton.LK.subset_cubeHull _).trans hn)

/-- **`thm:lk-main`(e), skeleton form, for the construction**: `LikThmMeanCentred` for the concrete experiment
`D.C.toExper`, the representation `F.toRep D.C 𝒰 H` and the unknown-mean data `D.meanExt`, from (P) and `FinHyps`. -/
theorem likThmMeanCentred_toRep {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V U 𝒰 H) :
    LikThmMeanCentred D.C.toExper (F.toRep D.C 𝒰 H) D.meanExt := by
  have hX := D.C.isCovExper_toExper
  have hM := repMatches_toRep h hP.2.1
  have hA := allMatches_toRep h
  exact D.likThmMeanCentred_of_zero (D.likThmMean0_gaussian_ev _ _
    (fun _ _ _ _ hAll => D.hd3_of_paperHyps hX h.h0 hM hA hAll)
    (fun _ _ _ _ hAll _ hD _ hS => D.hrate_of_paperHyps hX h.h0 hM hA hAll 0 hD hS)
    (fun _ _ _ _ _ => D.hinfo_of_paperHyp0 hX h.h0) (fun _ _ _ _ _ => D.hscore0_of_paperHyp0 hX h.h0)
    (fun _ _ _ _ hAll => D.dAdm_Dpr_toRep h.h0 hAll))

/-- **`thm:lk-main`(e) on the concrete Gaussian experiment with an unknown mean**, from the paper's hypotheses only
(the sets (P) and (F1)–(F5), (E), (N), (K), (B) on `Uₙ`, `𝒰ₙ × H` in finite form, `FinHyps`): with data
`y = Mₙξ + Y`, `Y ~ N(0,Σₙ(0,η₀))`, for every `ξ`, every REML (`G = LA`) and every profile (`G = Lpr`) maximizer `S`
over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ(y - Mₙξ) + o_P(1)` under `Pξ`, `Zₙ`, `Γₙ` the score and information of the
known-mean model `D.C.toExper` at `η₀`. -/
theorem likThmMean_concrete {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V U 𝒰 H) :
    ∀ ξ : Fin r₀ → ℝ, ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
      ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 -
        (D.C.toExper.Γ n D.C.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.η₀ (y - D.meanVec n ξ)‖) :=
  fun ξ G hG S hS => (D.likThmMeanCentred_toRep hP h).e U 𝒰 H H₁ (allHyp_toRep hP h) ξ G hG S hS

/-- **`thm:lk-main` (a)–(f) on the concrete Gaussian experiment**, from the paper's hypotheses only: the conclusions
of `likThm_concrete` ((a)–(d), (f), for the known-mean model `D.C.toExper`) and of `likThmMean_concrete` ((e), for
the same covariance model with an unknown mean `Mₙξ`). -/
theorem likThm_full_concrete {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V U 𝒰 H) :
    (let X := D.C.toExper
    (LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X ∧ LamAt X X.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) ∧ MutContig (Pb X X.η₀) (Pb X η) ∧
      LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖)) ∧
    (∀ ηs ∈ H, ∀ η ∈ H,
      (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
        ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j)) →
        ExpandsUnder X (oneStepEst X.sc Ihat T ηs) η η) ∧
      ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
        ExpandsUnder X T ηs ηs → ExpandsUnder X T η η ∧ AttainsAt X T η) ∧
    (∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S →
      ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖)) ∧
    BvMAt X U H₁ ∧
    (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
      Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ X.L n u η ω}) atTop (𝓝 0) →
      Tendsto (fun n => t n + logdet n) atTop atTop →
      (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) → BvMAtTV X U' H₁)) ∧
    (∀ ξ : Fin r₀ → ℝ, ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
      ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 -
        (D.C.toExper.Γ n D.C.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.η₀ (y - D.meanVec n ξ)‖)) :=
  ⟨likThm_concrete hP h, D.likThmMean_concrete hP h⟩

end Concrete

end MeanData

end MLEJets.MeanE
