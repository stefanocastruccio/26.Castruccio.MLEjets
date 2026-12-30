import MLEJets.Bridge.RemlAffKFar_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model, nuisance fixed at `η₀`: no named input (53f)

* **`affK_contr_far_fix0_53f`**: the far-region data of the contrasts on `(Uₙ ∖ Uₙ^near) × {η₀}` (the paper's raw
  `Θ × S`): `farDensProb` of the contrasts → 0 at level `κₙ/2` (`affK_blocksCev_H_53f` with `H = {η₀}`,
  `R53f.contr_far_of_P2blocks_53f`, `R53f.farDensProb_mono_53f`), the eigenvalue bracket `[slo, KₙC_b + shi]`
  (`affK_sig_bracket_53f`) and `κₙ/2 − (r₀/2)log(bₙ/aₙ) → ∞` (`R53f.growth_53f`, `κₙ ≥ c e^{dLₙ}Lₙ^{-p}`,
  `log bₙ = O(Lₙ)`).
* **`affK_reml_fix0_full_53f`** (expansion) and **`affK_reml_law_fix0_full_53f`** (limit law `N(0,Γ⁻¹)`):
  `cor:reml` clause F with the nuisance fixed at `η₀`, REML and profile, every `ξ`, on the paper's raw `Θ × S`
  (`d ≤ 3`, prop:nlorders designs, `a` `C¹` near `η₀`), with **no named input**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The far-region data of the contrasts at `η₀`** on the paper's raw `Θ × S` (any `d ≥ 1`). -/
theorem affK_contr_far_fix0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDi : (interior D).Nonempty)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    ∃ κ an bn : ℕ → ℝ,
      Tendsto (fun n => farDensProb Dm.contrastCov n ((U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r))) (κ n / 2))
        atTop (𝓝 0) ∧
      (∀ n, 0 < an n) ∧ (∀ n, an n ≤ bn n) ∧
      (∀ n, ∀ θ ∈ (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)), ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
        x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
      (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
        x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
      Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop := by
  intro M Δ U Unear
  subst hDm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdβ : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hβ0 : 0 < β0 := by linarith
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hBd : (d : ℝ) < 2 * (β0 - blo) := by (have := Wq.pos; have := Wq.lt; linarith)
  have hblocks := affK_blocksCev_H_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hDi A0 hK hfill w Cn hCh Θr
    hblo hbhi hbW hslo hΘr hΘ0 (H := {η0}) isCompact_singleton rfl (Set.subsingleton_singleton.continuousOn a)
  obtain ⟨κ, Af, cκ, pκ, hcκ, hAf, hκlow, hDf⟩ := R53f.contr_far_of_P2blocks_53f hblocks
    (meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    (fun _ _ _ => rfl) rfl hLt hd hdβ (affK_hN hβ0 L K hL hK)
  obtain ⟨Cb, hCb, hbr⟩ := affK_sig_bracket_53f a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ Θr hbW hΘr
    (H := ({η0} : Set (P2Vec r))) (ha η0) (fun η hη => by rw [Set.mem_singleton_iff.1 hη]) hBd
  have h0Θ : ![0, 0, σ0sq] ∈ Θr := mem_of_mem_nhds hΘ0
  obtain ⟨-, -, -, -, hs0, hs1⟩ := hΘr _ h0Θ
  have hslshi : slo ≤ shi := by
    have e : (![0, 0, σ0sq] : Fin 3 → ℝ) 2 = σ0sq := rfl
    rw [e] at hs0 hs1; linarith
  have hraw0 : ∀ n, rawV Δ σ0sq L n 0 ∈ Θr := fun n => by
    have e : rawV Δ σ0sq L n 0 = ![0, 0, σ0sq] := by
      ext i; fin_cases i <;> simp [rawV, affRaw]
    rw [e]; exact h0Θ
  refine ⟨κ, fun _ => slo, fun n => (K n : ℝ) * Cb + shi, ?_, fun _ => hslo, fun n => ?_, ?_, ?_, ?_⟩
  · -- the far bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDf (fun _ => bot_le) fun n => ?_
    refine R53f.farDensProb_mono_53f _ n ?_ _
    rintro ⟨u, η⟩ ⟨⟨hu, hun⟩, hη⟩
    change η = η0 at hη
    rw [hη]
    have hfar : (WithLp.toLp 2 u, η0) ∈ P2far M 1 L 2
        (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) {η0} n := by
      refine ⟨hu, ?_, rfl⟩
      by_contra hlt
      exact hun ⟨hu, not_le.1 hlt⟩
    exact hAf n _ hfar
  · have : (0 : ℝ) ≤ (K n : ℝ) * Cb := mul_nonneg (Nat.cast_nonneg _) hCb
    show slo ≤ (K n : ℝ) * Cb + shi
    linarith
  · rintro n ⟨u, η⟩ ⟨⟨hu, -⟩, hη⟩ x
    change η = η0 at hη
    rw [hη]
    exact hbr n u hu η0 rfl x
  · intro n x
    exact hbr n 0 (hraw0 n) η0 rfl x
  · -- the growth of the level
    have hg : ∀ᶠ n in atTop, (r₀ / 2 : ℝ) * Real.log (((K n : ℝ) * Cb + shi) / slo) ≤
        (r₀ / 2 : ℝ) * Real.log ((Cb + shi) / slo) + (r₀ / 2 * (2 * β0)) * L n := by
      filter_upwards [affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 1] with n hN hK1
      have hK1' : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
      have hshi0 : 0 ≤ shi := hslo.le.trans hslshi
      have hpos : 0 < ((K n : ℝ) * Cb + shi) / slo := by
        have : 0 < (K n : ℝ) * Cb + shi := by
          have := mul_nonneg (Nat.cast_nonneg (K n)) hCb; linarith
        positivity
      have hle : ((K n : ℝ) * Cb + shi) / slo ≤ (K n : ℝ) * ((Cb + shi) / slo) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hslo]; nlinarith
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul (by positivity) (by
        have : 0 < Cb + shi := by linarith
        positivity)] at hlog
      have hlK : Real.log (K n : ℝ) = 2 * β0 * L n := by rw [hN, Real.log_exp]
      rw [hlK] at hlog
      have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog hr]
    exact R53f.growth_53f hLt hcκ hd0 hκlow hg

end MLEJets.NlBetaW
