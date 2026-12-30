import MLEJets.Bridge.P2CNuisKLH_52c

/-!
# `thm:part2`(c): the nuisance bracket of the covariance for the Matérn link family

Paper: `supp/part2.tex` l.599–602 (spectral ratio "on `𝒰ₙ × H`"), l.623–627 (the nuisance bounds of
`sec:nuggetlan` give `f_{ϑ₀,η} ≍ f₀` uniformly). For the (c) model the nuisance enters only through the range
`a(η)`: `f_{θ,η}/f_{θ,η₀} = ((a(η₀)+|ω|²)/(a(η)+|ω|²))^{b(β)}`, bounded above and below uniformly in `ω`, in `η` with
`a(η) ∈ [a₋, a₊]` and in `θ` with `b(β) ≤ B̄`. Hence `Σₙ(u,η)` and `Σₙ(u,η₀)` are Loewner-comparable with constants
not depending on `n`, `u` or `η` (no restriction on `d`):

* `P2CovData.Sig_bracket_of_F_ratio` (generic): a pointwise ratio bound of the spectral densities gives the Loewner
  bracket of the noisy covariances;
* `rpow_ratio_le`, `le_rpow_ratio`: `min(A'/A,1)^B̄ ≤ ((A'+x²)/(A+x²))^b ≤ max(A'/A,1)^B̄`, `0 ≤ b ≤ B̄`;
* `linkEll_exp_ratio`; **`affModelK_Sig_bracket_eta_52c`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean Set GaussianLean.Skeleton

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

/-- **Loewner bracket from a ratio of spectral densities**: `lo·F(u,η') ≤ F(u,η) ≤ hi·F(u,η')` pointwise with
`0 ≤ lo ≤ 1 ≤ hi` gives `lo·Σₙ(u,η') ≤ Σₙ(u,η) ≤ hi·Σₙ(u,η')` (the noise part does not depend on the nuisance). -/
theorem Sig_bracket_of_F_ratio (n : ℕ) (u : P2Vec q) (η η' : P2Vec r) {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1)
    (hhi1 : 1 ≤ hi) (hlo : ∀ ω, lo * C.F n u η' ω ≤ C.F n u η ω) (hhi : ∀ ω, C.F n u η ω ≤ hi * C.F n u η' ω)
    (x : Fin (C.K n) → ℝ) :
    lo * (x ⬝ᵥ (C.Sig n u η' *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ hi * (x ⬝ᵥ (C.Sig n u η' *ᵥ x)) := by
  obtain ⟨h1, h2⟩ := specCov_bracket_of_ratio (C.x n) (C.F_int n u η) (C.F_int n u η') hlo hhi x
  have hsp : 0 ≤ x ⬝ᵥ (specCov volume (C.x n) (C.F n u η') *ᵥ x) := by
    have := (specCov_posSemidef (μ := volume) (C.x n) (C.F_nonneg n u η') (C.F_int n u η')).dotProduct_mulVec_nonneg x
    simpa using this
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i)
  have hnv : 0 ≤ C.nv n u * (x ⬝ᵥ x) := mul_nonneg (C.nv_pos n u).le hxx
  simp only [P2CovData.Sig, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  constructor
  · nlinarith
  · nlinarith

end P2CovData

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton

lemma mediant_le_max {A A' t : ℝ} (hA : 0 < A) (hA' : 0 < A') (ht : 0 ≤ t) :
    (A' + t) / (A + t) ≤ max (A' / A) 1 := by
  rw [div_le_iff₀ (by linarith)]
  rcases le_total A' A with h | h
  · have : 1 ≤ max (A' / A) 1 := le_max_right _ _
    nlinarith
  · have h1 : A' / A ≤ max (A' / A) 1 := le_max_left _ _
    have h2 : 1 ≤ A' / A := by rw [le_div_iff₀ hA]; linarith
    have h3 : A' = A' / A * A := by field_simp
    have h4 : 0 ≤ max (A' / A) 1 - A' / A := by linarith
    nlinarith

lemma min_le_mediant {A A' t : ℝ} (hA : 0 < A) (hA' : 0 < A') (ht : 0 ≤ t) :
    min (A' / A) 1 ≤ (A' + t) / (A + t) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total A' A with h | h
  · have h1 : min (A' / A) 1 ≤ A' / A := min_le_left _ _
    have h1' : min (A' / A) 1 ≤ 1 := min_le_right _ _
    have h3 : A' = A' / A * A := by field_simp
    have h0 : 0 ≤ min (A' / A) 1 := le_min (div_nonneg hA'.le hA.le) zero_le_one
    nlinarith
  · have : min (A' / A) 1 ≤ 1 := min_le_right _ _
    have h0 : 0 ≤ min (A' / A) 1 := le_min (div_nonneg hA'.le hA.le) zero_le_one
    nlinarith

lemma rpow_ratio_le {A A' t b Bb : ℝ} (hA : 0 < A) (hA' : 0 < A') (ht : 0 ≤ t) (hb : 0 ≤ b) (hbB : b ≤ Bb) :
    ((A' + t) / (A + t)) ^ b ≤ max (A' / A) 1 ^ Bb := by
  have hpos : 0 < (A' + t) / (A + t) := by positivity
  have hM : 1 ≤ max (A' / A) 1 := le_max_right _ _
  calc ((A' + t) / (A + t)) ^ b ≤ max (A' / A) 1 ^ b :=
        Real.rpow_le_rpow hpos.le (mediant_le_max hA hA' ht) hb
    _ ≤ max (A' / A) 1 ^ Bb := Real.rpow_le_rpow_of_exponent_le hM hbB

lemma le_rpow_ratio {A A' t b Bb : ℝ} (hA : 0 < A) (hA' : 0 < A') (ht : 0 ≤ t) (hb : 0 ≤ b) (hbB : b ≤ Bb) :
    min (A' / A) 1 ^ Bb ≤ ((A' + t) / (A + t)) ^ b := by
  have hm0 : 0 < min (A' / A) 1 := lt_min (div_pos hA' hA) one_pos
  have hm1 : min (A' / A) 1 ≤ 1 := min_le_right _ _
  calc min (A' / A) 1 ^ Bb ≤ min (A' / A) 1 ^ b := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hbB
    _ ≤ ((A' + t) / (A + t)) ^ b := Real.rpow_le_rpow hm0.le (min_le_mediant hA hA' ht) hb

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)

/-- `e^{ℓ(θ,η,ω)} = ((a(η₀)+|ω|²)/(a(η)+|ω|²))^{b(θ₁)} e^{ℓ(θ,η₀,ω)}`. -/
lemma linkEll_exp_ratio (ha : ∀ η, 0 < a η) (θ : Fin 2 → ℝ) (η η' : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp (linkEll a B θ η ω) =
      ((a η' + ‖ω‖ ^ 2) / (a η + ‖ω‖ ^ 2)) ^ B.b (θ 1) * Real.exp (linkEll a B θ η' ω) := by
  have h1 : 0 < a η + ‖ω‖ ^ 2 := by have := ha η; positivity
  have h2 : 0 < a η' + ‖ω‖ ^ 2 := by have := ha η'; positivity
  rw [exp_linkEll a B ha, exp_linkEll a B ha, Real.div_rpow h2.le h1.le, Real.rpow_neg h1.le,
    Real.rpow_neg h2.le]
  have h3 : 0 < (a η' + ‖ω‖ ^ 2) ^ B.b (θ 1) := Real.rpow_pos_of_pos h2 _
  field_simp

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Nuisance bracket of the covariance of the (c) model**: for `a(η) ∈ [a₋, a₊]` and `b(β) ≤ B̄` at the point,
`min(a(η₀)/a₊,1)^B̄ Σₙ(u,η₀) ≤ Σₙ(u,η) ≤ max(a(η₀)/a₋,1)^B̄ Σₙ(u,η₀)` (any `d`, any design). -/
theorem affModelK_Sig_bracket_eta_52c (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r)
    {alo ahi Bb : ℝ} (halo : 0 < alo) (haη : alo ≤ a η ∧ a η ≤ ahi)
    (hb : Wq.data.b ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (WithLp.toLp 2 u) 1) ≤ Bb)
    (x : Fin (K n) → ℝ) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    min (a η0 / ahi) 1 ^ Bb * (x ⬝ᵥ (C.Sig n u η0 *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ max (a η0 / alo) 1 ^ Bb * (x ⬝ᵥ (C.Sig n u η0 *ᵥ x)) := by
  intro C
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set θ := P.cpt L (P.natΔ L K xd σ0sq) n (WithLp.toLp 2 u)
  have hβm0 : 0 < βm := by
    have : (1 : ℝ) ≤ d ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · right; exact_mod_cast h
      · left; exact_mod_cast h
    rcases this with h | h
    · linarith
    · have := Wq.pos; linarith
  have hb0 : 0 ≤ Wq.data.b (θ 1) := (hβm0.trans (Wq.data.lt _)).le
  have hBb : 0 ≤ Bb := hb0.trans hb
  have haη0 := ha η0
  have haηp := ha η
  have hlo0 : 0 < min (a η0 / ahi) 1 := lt_min (div_pos haη0 (halo.trans_le (haη.1.trans haη.2))) one_pos
  refine (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig_bracket_of_F_ratio n (WithLp.toLp 2 u) η η0
    (Real.rpow_nonneg hlo0.le _) (Real.rpow_le_one hlo0.le (min_le_right _ _) hBb)
    (Real.one_le_rpow (le_max_right _ _) hBb) (fun ω => ?_) (fun ω => ?_) x
  · show _ * Real.exp (linkEll a Wq.data θ η0 ω) ≤ Real.exp (linkEll a Wq.data θ η ω)
    rw [linkEll_exp_ratio a Wq.data ha θ η η0 ω]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine le_trans ?_ (le_rpow_ratio haηp haη0 (sq_nonneg _) hb0 hb)
    refine Real.rpow_le_rpow hlo0.le (min_le_min ?_ le_rfl) hBb
    exact div_le_div_of_nonneg_left haη0.le haηp haη.2
  · show Real.exp (linkEll a Wq.data θ η ω) ≤ _ * Real.exp (linkEll a Wq.data θ η0 ω)
    rw [linkEll_exp_ratio a Wq.data ha θ η η0 ω]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (rpow_ratio_le haηp haη0 (sq_nonneg _) hb0 hb).trans ?_
    refine Real.rpow_le_rpow (lt_max_of_lt_right one_pos).le (max_le_max ?_ le_rfl) hBb
    exact div_le_div_of_nonneg_left haη0.le halo haη.1

end MLEJets.NlBetaW

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The smoothness coordinate of the centred point: `β = β₀ + Δₙ₁u₁`. -/
lemma linkNlBeta_cpt_one (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (u : P2Vec (2 + 1)) :
    (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L Δ n u 1 = β0 + Δ n 1 * u 1 := by
  simp [NlBetaFamily.cpt, cmap, uncentreCLM_apply, linkNlBeta, P1ScoreFamily.jetΔ]


set_option maxHeartbeats 2000000 in
/-- **(KH) for the (c) model: the divergence bound with the nuisance free**, on the near part of the paper's raw
`Θ × S` and for every `η ∈ H` with `a(η) ∈ [a₋, a₊]`, from
* `htr`: the identification bound at `η₀`, `tr(Eₙ(u)²) ≥ c|u|² − C` on the near region (the input `htr` of
  `affModelK_hypK_of_trace`; the content of `ass:nlbeta`(iv) at `η₀`), and
* `hdiff`: the Hilbert–Schmidt perturbation bound `tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d` on the near region × `H`.
The spectral bracket on `near × H` is PROVED (`affModelK_hypF1_near` at `η₀` and `affModelK_Sig_bracket_eta_52c`).
Any `d`. -/
theorem affModelK_KH_52c (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (hah : alo ≤ ahi) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    {c C : ℝ} (hcpos : 0 < c) {Cd : ℝ} :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ Cd) →
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C' ≤ Cv.klM n u.ofLp η := by
  intro M Cv U htr hdiff
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  -- the η₀ bracket on the near region
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, |Δ n 0 * u 0| ≤ Bv 0 ∧ |Δ n 2 * u 2 / σ0sq| ≤ Bv 2 / σ0sq :=
    Eventually.of_forall fun n u hu => by
      have hb := rawV_near_box hσ hslo hΘr n u.ofLp hu.1 hu.2
      refine ⟨hb 0, ?_⟩
      rw [abs_div, abs_of_pos hσ]
      exact div_le_div_of_nonneg_right (hb 2) hσ.le
  obtain ⟨c1, C1, hc1, hF1⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    hcalU0
  have hsub : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, u ∈ P2near M 1 L (2 * 2) (P2near M 1 L 2 U) n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    exact ⟨hu, lt_of_lt_of_le hu.2 (div_le_div_of_nonneg_right (by norm_num) hLn.le)⟩
  have hbr0 : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ x : Fin (K n) → ℝ,
      c1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u.ofLp Cv.η₀ *ᵥ x) ∧
        x ⬝ᵥ (Cv.Sig n u.ofLp Cv.η₀ *ᵥ x) ≤ C1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) := by
    filter_upwards [hF1, hsub] with n hn hs u hu x
    obtain ⟨hlo, hhi, -⟩ := hn u (hs u hu) η0 rfl
    have heig : ∀ i, c1 ≤ 1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n)
        (R.r n u.ofLp R.η₀)).eigenvalues i ∧
        1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp R.η₀)).eigenvalues i
          ≤ C1 := fun i =>
      ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
    exact R.sig_bracket_of_eig hW n u.ofLp heig x
  -- the smoothness link is bounded on the near region
  set Bb := Wq.data.b (β0 + 1)
  have hbB : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 u.ofLp) 1) ≤ Bb := by
    filter_upwards [hLt.eventually_ge_atTop 2] with n hLn u hu
    rw [linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n]
    refine Wq.data.mono ?_
    have h2 : |Δ n 1 * u 1| < 2 / L n := hu.2
    have h3 : 2 / L n ≤ 1 := by rw [div_le_one (by linarith)]; exact hLn
    have := (abs_lt.1 (h2.trans_le h3)).2
    show β0 + Δ n 1 * u 1 ≤ β0 + 1
    linarith
  -- the bracket on near × H
  set lo := min (a η0 / ahi) 1 ^ Bb
  set hi := max (a η0 / alo) 1 ^ Bb
  have hahi : 0 < ahi := halo.trans_le hah
  have hBb0 : 0 ≤ Bb := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have := Wq.data.lt (β0 + 1)
    linarith
  have hlo0 : 0 < lo := Real.rpow_pos_of_pos (lt_min (div_pos (ha η0) hahi) one_pos) _
  have hhi0 : 0 < hi := Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  have hbrH : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H, ∀ x : Fin (K n) → ℝ,
      (lo * c1) * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u.ofLp η *ᵥ x) ∧
        x ⬝ᵥ (Cv.Sig n u.ofLp η *ᵥ x) ≤ (hi * C1) * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) := by
    filter_upwards [hbr0, hbB] with n h0 hb u hu η hη x
    obtain ⟨a1, a2⟩ := h0 u hu x
    obtain ⟨b1, b2⟩ := affModelK_Sig_bracket_eta_52c a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u.ofLp η
      halo (haH η hη) (hb u hu) x
    constructor
    · calc lo * c1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) = lo * (c1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x))) := by ring
        _ ≤ lo * (x ⬝ᵥ (Cv.Sig n u.ofLp Cv.η₀ *ᵥ x)) := mul_le_mul_of_nonneg_left a1 hlo0.le
        _ ≤ _ := b1
    · calc x ⬝ᵥ (Cv.Sig n u.ofLp η *ᵥ x) ≤ hi * (x ⬝ᵥ (Cv.Sig n u.ofLp Cv.η₀ *ᵥ x)) := b2
        _ ≤ hi * (C1 * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x))) := mul_le_mul_of_nonneg_left a2 hhi0.le
        _ = _ := by ring
  -- the trace at η₀ in the whitened coordinates of `Cv`
  have htrE : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n,
      c * ‖u‖ ^ 2 - C ≤ (Cv.Ef n u.ofLp Cv.η₀ * Cv.Ef n u.ofLp Cv.η₀).trace := by
    filter_upwards [htr] with n hn u hu
    have e1 := R.trace_sig_sq_eq hW n u.ofLp
    have e2 := Cv.trace_inv_mul_sub_one_sq_eq_Ef n u.ofLp Cv.η₀
    have e3 : (R.E n u.ofLp * R.E n u.ofLp).trace = (Cv.Ef n u.ofLp Cv.η₀ * Cv.Ef n u.ofLp Cv.η₀).trace :=
      e1.symm.trans e2
    exact (hn u hu).trans_eq e3
  set mm := (1 / 2) / max ((Real.sqrt (hi * C1) + 1) ^ 2) ((hi * C1) ^ 2 * (Real.sqrt (lo * c1)⁻¹ + 1) ^ 2)
    with hmm
  have hm : 0 < mm := by
    have : 0 < (Real.sqrt (hi * C1) + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨mm * (c / 2), mm * (C / 2 + Cd), by positivity, ?_⟩
  filter_upwards [hbrH, htrE, hdiff] with n hb ht hdf u hu η hη
  have hT : (c / 2) * ‖u‖ ^ 2 - (C / 2 + Cd) ≤ (Cv.Ef n u.ofLp η * Cv.Ef n u.ofLp η).trace := by
    have h1 := Cv.trace_Ef_sq_transfer n u.ofLp η Cv.η₀
    have h2 := ht u hu
    have h3 := hdf u hu η hη
    linarith
  have := Cv.klM_lower_of_bracket n u.ofLp η (mul_pos hlo0 hc1) (hb u hu η hη) hT
  rw [← hmm] at this
  linarith

end MLEJets.NlBetaW
