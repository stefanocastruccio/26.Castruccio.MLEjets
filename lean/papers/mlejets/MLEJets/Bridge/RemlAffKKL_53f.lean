import MLEJets.Bridge.RemlAffKNear_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model: (K) of the contrasts and `EigBdd` (53f)

* `R53f.dot_conj_53f`, **`R53f.specOn_of_bracket_53f`** (general): a Loewner bracket
  `cΣₙ(0,η₀) ≤ Σₙ(u,η) ≤ C'Σₙ(0,η₀)` on `𝒰ₙ × H` gives (F1) (`SpecOn`) for any `L²` representation that whitens `Σ`.
* **`affK_eigBdd_53f`**: `EigBdd Γₙ(η₀)` for `affCovK` (ass:infoeps at the truth; (F4) of the model).
* **`affK_contr_kl_fix0_53f`**: (K) of the contrasts on the near part of the paper's raw `Θ × S`, at `η₀`
  (`affModelK_KH_paper_52c` at `H = {η₀}`, the bracket `affModelK_bracket_near4H_52j`, `specOn_of_bracket_53f`,
  `klM_contr_lower`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53f

open Matrix Filter Topology GaussianLean GaussianLean.L2Compression

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

/-- `x ⬝ (A S Aᵀ) x = (Aᵀx) ⬝ S (Aᵀx)`. -/
lemma dot_conj_53f {k : ℕ} (A S : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ ((A * S * Aᵀ) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **(F1) from a Loewner bracket**: if `R` whitens `Σ` (`V⁻¹ΣV⁻ᵀ = I + E`, `VVᵀ = Σₙ(0,η₀)`) and
`c·xᵀΣₙ(0,η₀)x ≤ xᵀΣₙ(u,η)x ≤ C'·xᵀΣₙ(0,η₀)x` on `𝒰ₙ × H`, then the spectrum of `I + Eₙ(u,η)` lies in `[c,C']`. -/
theorem specOn_of_bracket_53f {R : L2Rep q N m X} {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov Sig V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    {c C' : ℝ}
    (hbr : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, c * (x ⬝ᵥ (Sig n 0 R.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (Sig n u η *ᵥ x) ≤ C' * (x ⬝ᵥ (Sig n 0 R.η₀ *ᵥ x))) :
    R.SpecOn 𝒰 H c C' := by
  filter_upwards [hbr] with n hn u hu η hη i
  obtain ⟨hV, h0, h⟩ := hW n
  refine GaussianLean.eigenvalues_one_add_mem_of_quad' (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η))
    (fun x => ?_) i
  set y := ((V n)⁻¹)ᵀ *ᵥ x with hy
  have e1 : x ⬝ᵥ ((1 + l2Mat (R.ν n) (R.φ n) (R.r n u η)) *ᵥ x) = y ⬝ᵥ (Sig n u η *ᵥ y) := by
    have := h u η
    rw [show l2Mat (R.ν n) (R.φ n) (R.r n u η) = R.Eη n u η from rfl, ← this, dot_conj_53f]
  have e0 : x ⬝ᵥ x = y ⬝ᵥ (Sig n 0 R.η₀ *ᵥ y) := by
    rw [← h0, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hV, Matrix.transpose_one,
      Matrix.one_mulVec]
  rw [e1, e0]
  exact hn u hu η hη y

end MLEJets.Bridge.R53f

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`EigBdd Γₙ(η₀)` for `affCovK`** (ass:infoeps at the truth, no named input): (F4) of `affModelK`
(`affFamilyK_hypNlBetaLocal_nat` on the trivial design atoms), `Γₙ = gInfo(p2CovD) = gInfo(Dw(η₀))`. -/
theorem affK_eigBdd_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    EigBdd (fun n => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.Γ n
      (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀) := by
  obtain ⟨hLc, -, -⟩ := affFamilyK_hypNlBetaLocal_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill hcK hKn w Cn hw hCn (trivDesign _ (fun n _ => noiseFreq β0 (K n) ^ d)) one_pos
    (Eventually.of_forall fun n j => le_of_eq (one_mul _).symm) trivial (Or.inl trivial)
  obtain ⟨c, C, hc, hev, -⟩ := hLc.2.2.1
  have hE := eigBdd_of_euclid hc hev
  have hG := (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toP2IsCovAt.isGaussian
  have hX := (CovData.isCovExper_toExper (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)).isGaussianExper
  convert hE using 2 with n
  have h1 : (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.Γ n
      (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀ = _ := hX.Γ_eq n
  rw [h1, hG.Γ_eq n, affModelK_p2CovD_eq a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn]

set_option maxHeartbeats 4000000 in
/-- **(K) of the contrasts at `η₀`** on the near part `{u : ϑ(n,u) ∈ Θr, |Δₙ_β u_β| < 2/Lₙ}` of the paper's raw
`Θ × S` (no named input; any contrasts `A` with `k + r₀ = K`): `affModelK_KH_paper_52c` at `H = {η₀}`
(the Hilbert–Schmidt nuisance term vanishes), the Loewner bracket on `P2near(4, box)` (`affModelK_bracket_near4H_52j`)
turned into (F1) for `affL2RepNat` (`R53f.specOn_of_bracket_53f`), and the compression `klM_contr_lower`. -/
theorem affK_contr_kl_fix0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hCh : 0 < Ch) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {r₀ : ℕ} (hk : ∀ n, k n + r₀ = K n) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (fun n => {v : P2Vec (2 + 1) |
            rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) n},
      ∀ η ∈ ({η0} : Set (P2Vec r)),
        c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) A hA).klM n u η := by
  set M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  -- (K) of the full data at `η₀`
  have hdiff0 : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n,
      ∀ η ∈ ({η0} : Set (P2Vec r)),
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ 0 := by
    refine Eventually.of_forall fun n u hu η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    have e : Cv.η₀ = η0 := rfl
    rw [e, sub_self, Matrix.zero_mul, Matrix.trace_zero]
  obtain ⟨c', C', hc', hkl⟩ := affModelK_KH_paper_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK
    hfill hCh w Cn Θr hslo hΘr (H := {η0}) isCompact_singleton (Set.singleton_nonempty _)
    (Set.subsingleton_singleton.continuousOn a) hdiff0
  -- (F1) on `P2near(4, box) × {η₀}`
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  obtain ⟨cb, Cb, hcb, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn Bv
    (H := {η0}) (alo := a η0) (ahi := a η0) (ha η0) le_rfl
    (fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact ⟨le_rfl, le_rfl⟩)
  set 𝒰 : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ P2near M 1 L 4 (P2box Δ Bv) n} with h𝒰
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hspec : R.SpecOn 𝒰 ({η0} : Set (P2Vec r)) cb Cb :=
    R53f.specOn_of_bracket_53f hW (hbr.mono fun n hn u hu η hη x => hn u hu η hη x)
  have hint : ∀ n u η, R.IntSymb n (R.r n u η) := fun n u η => P2CovData.l2Rep_intSymb _ _ _ _ n u η
  have hU : ∀ᶠ n in atTop, {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n} ⊆ 𝒰 n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    refine ⟨fun b => rawV_near_box hσ hslo hΘr n u hu.1 hu.2 b, ?_⟩
    have h2 : |Δ n 1 * u 1| < 2 / L n := hu.2
    have h24 : 2 / L n ≤ 4 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact lt_of_lt_of_le h2 h24
  have hkl' : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n},
      ∀ η ∈ ({η0} : Set (P2Vec r)), c * ‖u‖ ^ 2 - C₀ ≤ Cv.klM n u η := by
    refine ⟨c', C', hc', hkl.mono fun n hn u hu η hη => ?_⟩
    have h := hn (WithLp.toLp 2 u) hu η hη
    have hnu : ‖u‖ ≤ ‖WithLp.toLp 2 u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2 + 1))) i
    have hsq : ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnu 2
    have : c' * ‖u‖ ^ 2 ≤ c' * ‖WithLp.toLp 2 u‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hc'.le
    exact le_trans (by linarith) h
  exact klM_contr_lower (C := Cv) A hA hW rfl hint hk hcb hspec hU hkl'

end MLEJets.NlBetaW
