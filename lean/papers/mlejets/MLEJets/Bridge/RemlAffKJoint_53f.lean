import MLEJets.Bridge.RemlAffKFix0Paper_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model, nuisance maximised jointly over a compact convex `H` (53f)

* `affK_contr_kl_H_53f`: (K) of the contrasts on the near part `× H` (`d ≤ 3`).
* `affK_contr_far_H_53f`: the far-region data of the contrasts on `(Uₙ ∖ Uₙ^near) × H`.
* **`affK_reml_jointH_53f`** (expansion) and **`affK_reml_law_jointH_53f`** (limit law): REML and profile
  maximisers over `{u : ϑ(n,u) ∈ Θr} × H` (`H` compact convex, `η₀ ∈ H`, `a` `C¹` on an open `O ⊇ H`, `d ≤ 3`),
  every `ξ`. Derived: (d3) at `η₀`, `lem:remlfin`, (K), `TailHSBody` of the contrasts over `H`, `EigBdd`, the far
  region over `H`, contiguity. **Two named inputs**: `ContrNuisRem` of the contrasts over `H` (the uniform-in-`η`
  part of (d3) for `(V_A, Π_A)`) and the admissibility of the profile term `Dpr` on the near part `× H`.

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
/-- **(K) of the contrasts uniformly over a compact `H ∋ η₀`** (`d ≤ 3`, `a` continuous on `H`) on the near part `{u : ϑ(n,u) ∈ Θr, |Δₙ_β u_β| < 2/Lₙ}` of the paper's raw
`Θ × S` (no named input; any contrasts `A` with `k + r₀ = K`): `affModelK_KH_paper_52c` at `H = {η₀}`
(the Hilbert–Schmidt nuisance term vanishes), the Loewner bracket on `P2near(4, box)` (`affModelK_bracket_near4H_52j`)
turned into (F1) for `affL2RepNat` (`R53f.specOn_of_bracket_53f`), and the compression `klM_contr_lower`. -/
theorem affK_contr_kl_H_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hCh : 0 < Ch) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hd3 : d ≤ 3) {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {r₀ : ℕ} (hk : ∀ n, k n + r₀ = K n) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (fun n => {v : P2Vec (2 + 1) |
            rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) n},
      ∀ η ∈ H,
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
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Cd, hCd⟩ := affModelK_hdiff_core_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0 w Cn
    (max |tlo| |thi| + 4) halo haB (haB η0 hη0)
  have hdiff0 : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n,
      ∀ η ∈ H,
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ Cd := by
    filter_upwards [hCd, hLt.eventually_gt_atTop 0] with n hn hLn u hu η hη
    have hb := rawV_near_box hσ hslo hΘr n u.ofLp hu.1 hu.2
    have h2 : |Δ n 1 * u 1| < 2 / L n := hu.2
    have h24 : 2 / L n ≤ 4 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact hn u (hb 0) (lt_of_lt_of_le h2 h24) η hη
  obtain ⟨c', C', hc', hkl⟩ := affModelK_KH_paper_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK
    hfill hCh w Cn Θr hslo hΘr hHc ⟨η0, hη0⟩ haH hdiff0
  -- (F1) on `P2near(4, box) × {η₀}`
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  obtain ⟨cb, Cb, hcb, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn Bv
    halo hah haB
  set 𝒰 : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ P2near M 1 L 4 (P2box Δ Bv) n} with h𝒰
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hspec : R.SpecOn 𝒰 H cb Cb :=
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
      ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ Cv.klM n u η := by
    refine ⟨c', C', hc', hkl.mono fun n hn u hu η hη => ?_⟩
    have h := hn (WithLp.toLp 2 u) hu η hη
    have hnu : ‖u‖ ≤ ‖WithLp.toLp 2 u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (2 + 1))) i
    have hsq : ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnu 2
    have : c' * ‖u‖ ^ 2 ≤ c' * ‖WithLp.toLp 2 u‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hc'.le
    exact le_trans (by linarith) h
  exact klM_contr_lower (C := Cv) A hA hW rfl hint hk hcb hspec hU hkl'


set_option maxHeartbeats 4000000 in
/-- **The far-region data of the contrasts over a compact `H ∋ η₀`** (`a` continuous on `H`) on the paper's raw `Θ × S` (any `d ≥ 1`). -/
theorem affK_contr_far_H_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H)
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
      Tendsto (fun n => farDensProb Dm.contrastCov n ((U n \ Unear n) ×ˢ H) (κ n / 2))
        atTop (𝓝 0) ∧
      (∀ n, 0 < an n) ∧ (∀ n, an n ≤ bn n) ∧
      (∀ n, ∀ θ ∈ (U n \ Unear n) ×ˢ H, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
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
    hblo hbhi hbW hslo hΘr hΘ0 hHc hη0 haH
  obtain ⟨κ, Af, cκ, pκ, hcκ, hAf, hκlow, hDf⟩ := R53f.contr_far_of_P2blocks_53f hblocks
    (meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    (fun _ _ _ => rfl) rfl hLt hd hdβ (affK_hN hβ0 L K hL hK)
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Cb, hCb, hbr⟩ := affK_sig_bracket_53f a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ Θr hbW hΘr
    (H := H) halo (fun η hη => (haB η hη).1) hBd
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
    have hfar : (WithLp.toLp 2 u, η) ∈ P2far M 1 L 2
        (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) H n := by
      refine ⟨hu, ?_, hη⟩
      by_contra hlt
      exact hun ⟨hu, not_le.1 hlt⟩
    exact hAf n _ hfar
  · have : (0 : ℝ) ≤ (K n : ℝ) * Cb := mul_nonneg (Nat.cast_nonneg _) hCb
    show slo ≤ (K n : ℝ) * Cb + shi
    linarith
  · rintro n ⟨u, η⟩ ⟨⟨hu, -⟩, hη⟩ x
    exact hbr n u hu η hη x
  · intro n x
    exact hbr n 0 (hraw0 n) η0 hη0 x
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


set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance maximised jointly over a compact convex `H`, expansion** (affine-link Matérn,
`d ≤ 3`, prop:nlorders designs, the paper's raw `Θ × S`): every REML or profile maximiser over `Uₙ × H` satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under every `P_ξ`. Named: `ContrNuisRem` of the contrasts over `H` and the
admissibility of `Dpr` over the near part `× H`. -/
theorem affK_reml_jointH_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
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
    -- named (1): the nuisance remainder of the contrasts over `H`
    ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H →
    -- named (2): admissibility of the profile term over the near part `× H`
    (∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n) →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro M Δ U Unear hrem hdadm ξ G hG S hS
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨κ, an, bn, hDf, han, hab, heig, heig0, hκ⟩ := affK_contr_far_H_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd
    σ0sq hσ hL hDi A0 hK hfill w Cn hCh Θr hblo hbhi hbW hslo hΘr hΘ0 hHc hη0 haH X hX Ac hspan hk hDm
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    subst hDm
    exact affK_eigBdd_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η := by
    subst hDm
    exact affK_contr_kl_H_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn Θr
      hslo hΘr hd3 hHc hη0 haH _ _ hk
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H := by
    subst hDm
    exact affK_contr_tailHSBody_raw_53f a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w
      Cn Θr hslo hΘr hHc hHcv hη0 hO hHO hDa hDac _ _
  have hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n := fun T =>
    rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr hΘ0 T
  have hsub : ∀ n, Unear n ⊆ U n := fun n u hu => hu.1
  exact affK_reml_red_eta0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball subset_rfl hrem htail hklA hEig hη0 hdadm hsub (fun n => subset_rfl) hDf han hab heig heig0 hκ ξ G hG S hS

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance maximised jointly over `H`, limit law** (hypotheses of
`affK_reml_jointH_53f`). -/
theorem affK_reml_law_jointH_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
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
    -- named (1): the nuisance remainder of the contrasts over `H`
    ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H →
    -- named (2): admissibility of the profile term over the near part `× H`
    (∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n) →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δ U Unear hrem hdadm ξ G hG S hS
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨κ, an, bn, hDf, han, hab, heig, heig0, hκ⟩ := affK_contr_far_H_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd
    σ0sq hσ hL hDi A0 hK hfill w Cn hCh Θr hblo hbhi hbW hslo hΘr hΘ0 hHc hη0 haH X hX Ac hspan hk hDm
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    subst hDm
    exact affK_eigBdd_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η := by
    subst hDm
    exact affK_contr_kl_H_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn Θr
      hslo hΘr hd3 hHc hη0 haH _ _ hk
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H := by
    subst hDm
    exact affK_contr_tailHSBody_raw_53f a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w
      Cn Θr hslo hΘr hHc hHcv hη0 hO hHO hDa hDac _ _
  have hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n := fun T =>
    rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr hΘ0 T
  have hsub : ∀ n, Unear n ⊆ U n := fun n u hu => hu.1
  intro hSm
  exact affK_reml_law_of_expand_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hEig ξ
    (affK_reml_red_eta0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball subset_rfl hrem htail hklA hEig hη0 hdadm hsub (fun n => subset_rfl) hDf han hab heig heig0 hκ ξ G hG S hS) hSm

end MLEJets.NlBetaW
