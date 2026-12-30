import MLEJets.Bridge.FarUMean
import MLEJets.FarContrastAffinity
import MLEJets.CorFar
import GaussianLean.Elementary.RateGrowth

/-!
# `thm:far-U` from the block-level inputs of `cor:far`

`supp/tool_far.tex`, Theorem `thm:far-U`. `MLEJets.Bridge.far_U_a/_b/_d` and `MeanData.far_U_c_concrete` take the
far bound in density form (`farDensProb`, for the data, resp. for the contrasts `AᵀΣA`) as an input. Here that input
is derived, for the data and for the contrasts alike, from **the same data**: a `FarBlockData` at each `n` (cover by
cubes, brackets (FR1), (FR2) on the two blocks of the statistic `𝐗` (`FarBlock`), separation (FR3)), the budget of
`prop:far`, `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)`. These are the inputs of `cor:far` in its block form
(`prop_far_of_blocks`, where the affinity bound `hAff` of `FarData` is proved from the blocks); `lem:far-contrast`
(`lem_far_contrast`) needs nothing more. So:

* `FarBlockData.prob_le` (`prop:far`), `FarBlockData.prob_contrast_le` (`lem:far-contrast`, factor `e^{5r₀}`);
* `farDensProb_tendsto_of_blocks`, `farDensProb_contrast_tendsto_of_blocks`: the far bounds at `t = κₙ/2` tend to `0`;
* `far_U_a_blocks`, `far_U_b_blocks`: (a), (b);
* `far_U_c_blocks`: (c) for REML and profile likelihood with the contrast far bound derived; besides (U1) and the
  far-block data only the paper's eigenvalue bracket of (c) remains (`heig`, `heig0`, with `log(bₙ/aₙ) ≤ A + BLₙ`,
  i.e. eigenvalues in `[n^{-C}, n^C]` and `log n ≤ A + BL`, true in the three settings), and the rate
  `κₙ ≥ c e^{eLₙ}Lₙ^{-a}` that `cor:far` uses in each setting (`cor_far_budget_a/_b/_c`, input `hm`);
* `far_U_d_blocks`: (d) with the growth `κₙ/2 + log det Δₙ → ∞` derived from `log det Δₙ ≥ -(A + BLₙ)` (the paper's
  `Δ_{n,aa} ≥ n^{-C}`) and the same rate of `κₙ`, and the volume bound derived from `Uₙ = {Λₙ(θ - θ₀) : θ ∈ Θ}`
  (`Λₙ` linear, `|det Λₙ| = 1/det Δₙ`, `vol Θ < ∞`): `vol Uₙ = vol Θ / det Δₙ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.FarBlocks

open MeasureTheory Filter Topology Matrix Real Finset GaussianLean GaussianLean.Density
open scoped ENNReal

/-- The constants of `prop_far_of_blocks`: `c_A = ½ min{1/18, ζ(½)}`. -/
noncomputable def cA : ℝ := (1 / 2) * min (1 / 18) (zeta (1 / 2))

/-- `C_A = 81/32`. -/
noncomputable def CA : ℝ := 81 / 32

lemma cA_nonneg : 0 ≤ cA := mul_nonneg (by norm_num) (le_min (by norm_num) (zeta_nonneg _))

/-- **The inputs of `prop:far` in block form at one sample size** (`prop_far_of_blocks`), for the truth `S₀` and the
covariances `Sig θ` on the far set `Θfar`: the cover by cubes, the brackets (FR1) with `δ ≥ 0`, (FR2) on the blocks
`𝒦₊`, `𝒦₋` of the statistic (`FarBlock`, `ε̄ = ε + ε' ≤ 1/20`), the labels and (FR3) separation. -/
structure FarBlockData (Θ ι κ' : Type*) [DecidableEq κ'] (c₀ : ℝ) {dim : ℕ} (S₀ : Matrix (Fin dim) (Fin dim) ℝ)
    (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (Θfar : Set Θ) where
  s : Finset ι
  hs : s.Nonempty
  cube : ι → Set Θ
  hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q
  Sm : ι → Matrix (Fin dim) (Fin dim) ℝ
  Ssig : ι → Matrix (Fin dim) (Fin dim) ℝ
  Sn : ι → Matrix (Fin dim) (Fin dim) ℝ
  hSm : ∀ Q, (Sm Q).PosDef
  hSp : ∀ Q, (Ssig Q + Sn Q).PosDef
  δ : ℝ
  δ' : ℝ
  ε : ℝ
  ε' : ℝ
  L : ℝ
  hδ0 : 0 ≤ δ
  h0 : 0 ≤ ε
  h0' : 0 ≤ ε'
  hε : ε + ε' ≤ 1 / 20
  hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef
  hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Ssig Q + Sn Q - Sig θ).PosSemidef
  hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - (Ssig Q + Sn Q)).PosSemidef
  K : Finset κ'
  xp : ι → κ' → ℝ
  xc : ι → κ' → ℝ
  hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ'
  hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1
  bp : (Q : ι) → FarBlock S₀ (Ssig Q) (Sn Q) ε ε'
  bm : (Q : ι) → FarBlock S₀ (Ssig Q) (Sn Q) ε ε'
  hplus : ∀ Q ∈ s, ∀ i, (bp Q).d₀ i ≤ exp 1 * (bp Q).dg i
  hminus : ∀ Q ∈ s, ∀ j, (bm Q).dg j ≤ exp (-1) * (bm Q).d₀ j
  kp : (Q : ι) → Fin (bp Q).m → κ'
  km : (Q : ι) → Fin (bm Q).m → κ'
  hkp : ∀ Q ∈ s, ∀ i, kp Q i ∈ K
  hkm : ∀ Q ∈ s, ∀ j, km Q j ∈ K
  hcard : ∀ Q ∈ s, ∀ k ∈ K,
    (univ.filter fun i => kp Q i = k).card + (univ.filter fun j => km Q j = k).card = 2
  hx : ∀ Q ∈ s, ∀ i, Real.log ((bp Q).dg i / (bp Q).d₀ i) = xp Q (kp Q i)

namespace FarBlockData

variable {Θ ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} {dim : ℕ} {S₀ : Matrix (Fin dim) (Fin dim) ℝ}
  {Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ} {Θfar : Set Θ}

/-- `κ = c_A c₀ m/L²`, `m = 2#𝒦`. -/
noncomputable def kap (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) : ℝ := cA * c₀ * (2 * B.K.card) / B.L ^ 2

/-- The budget of `prop:far`: `¼ dim δ + c_A m δ' + C_A m ε̄² ≤ κ/2`. -/
def budget (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) : Prop :=
  dim * B.δ / 4 + cA * (2 * B.K.card) * B.δ' + CA * (2 * B.K.card) * (B.ε + B.ε') ^ 2 ≤ B.kap / 2

/-- **`prop:far`** for block data (`prop_far_of_blocks`). -/
theorem prob_le (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) (hS₀ : S₀.PosDef) (hSig : ∀ θ, (Sig θ).PosDef) (t : ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussDens S₀ x))
        {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens S₀ x) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (Sig θ) x)} ≤
      ENNReal.ofReal (B.s.card * exp (t / 2 + dim * B.δ / 4 + cA * (2 * B.K.card) * B.δ'
        + CA * (2 * B.K.card) * (B.ε + B.ε') ^ 2 - B.kap)) := by
  have h := prop_far_of_blocks B.s B.hs Θfar B.cube B.hcover S₀ Sig B.Sm B.Ssig B.Sn hS₀ hSig B.hSm B.hSp B.δ B.δ'
    B.ε B.ε' c₀ B.L t B.h0 B.h0' B.hε B.hbr1 B.hbr2 B.hbrδ B.K B.xp B.xc B.hδ' B.hsep B.bp B.bm B.hplus B.hminus
    B.kp B.km B.hkp B.hkm B.hcard B.hx
  refine h.trans (le_of_eq ?_)
  simp only [kap, cA, CA]

/-- **`lem:far-contrast`** for block data: the contrasts `CY` (`C` with `n'` independent rows), factor `e^{5r₀}`,
`r₀ = dim - n'`. -/
theorem prob_contrast_le (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) (hS₀ : S₀.PosDef) (hSig : ∀ θ, (Sig θ).PosDef)
    {n' : ℕ} (C : Matrix (Fin n') (Fin dim) ℝ) (hC : Function.Injective C.vecMul) (t : ℝ) :
    volume.withDensity (fun z => ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z))
        {z | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (C * Sig θ * Cᵀ) z)} ≤
      ENNReal.ofReal (B.s.card * exp (t / 2 + n' * B.δ / 4 + cA * (2 * B.K.card) * B.δ'
        + CA * (2 * B.K.card) * (B.ε + B.ε') ^ 2 - B.kap + 5 * ((dim - n' : ℕ) : ℝ))) := by
  have h := lem_far_contrast B.s B.hs Θfar B.cube B.hcover S₀ Sig B.Sm B.Ssig B.Sn hS₀ hSig B.hSm B.hSp B.δ B.δ'
    B.ε B.ε' c₀ B.L t B.h0 B.h0' B.hε B.hbr1 B.hbr2 B.hbrδ B.K B.xp B.xc B.hδ' B.hsep B.bp B.bm B.hplus B.hminus
    B.kp B.km B.hkp B.hkm B.hcard B.hx C hC
  refine h.trans (le_of_eq ?_)
  simp only [kap, cA, CA]

/-- Under the budget, at `t = κ/2`, the exponent is at most `-κ/4` (plus `extra`). -/
lemma exponent_le (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) (hb : B.budget) {n' : ℕ} (hn' : n' ≤ dim) :
    B.kap / 2 / 2 + n' * B.δ / 4 + cA * (2 * B.K.card) * B.δ' + CA * (2 * B.K.card) * (B.ε + B.ε') ^ 2 - B.kap
      ≤ -B.kap / 4 := by
  have : (n' : ℝ) * B.δ ≤ dim * B.δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn') B.hδ0
  unfold budget at hb
  linarith

end FarBlockData

/-! ## Along the sequence: the far bounds for the data and for the contrasts -/

open MLEJets.Bridge

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ}

/-- **The far bound (U2) for the data** from the block inputs of `cor:far`: `farDensProb C n Aₙ (κₙ/2) → 0`. -/
theorem farDensProb_tendsto_of_blocks (C : CovData m q N) {A : ℕ → Set ((Fin q → ℝ) × N)}
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀) (fun θ => C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0)) :
    Tendsto (fun n => farDensProb C n (A n) ((B n).kap / 2)) atTop (𝓝 0) := by
  have hN1 : ∀ n, (1 : ℝ) ≤ (B n).s.card := fun n => by exact_mod_cast (B n).hs.card_pos
  have hlim := far_tendsto_zero (fun n => ((B n).s.card : ℝ)) (fun n => (B n).kap) hN1 hκ hlog
  have hlim' : Tendsto (fun n => ENNReal.ofReal ((B n).s.card * exp (-(B n).kap / 4))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbud] with n hb
  refine ((B n).prob_le (C.Sig_pd n 0 C.η₀) (fun θ => C.Sig_pd n θ.1 θ.2) _).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 ((B n).exponent_le hb le_rfl)) (by positivity)

open MLEJets.MeanE in
/-- **The far bound for the contrasts** (`lem:far-contrast` with `prop:far`, along the sequence) from the **same**
block inputs, for the data `Mₙξ + Y`: `farDensProb (AᵀΣA) n Aₙ (κₙ/2) → 0`. -/
theorem farDensProb_contrast_tendsto_of_blocks [NormedAddCommGroup N] [NormedSpace ℝ N] {r₀ : ℕ}
    (D : MeanData m q N r₀) {A : ℕ → Set ((Fin q → ℝ) × N)}
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (D.C.Sig n 0 D.C.η₀) (fun θ => D.C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0)) :
    Tendsto (fun n => farDensProb D.contrastCov n (A n) ((B n).kap / 2)) atTop (𝓝 0) := by
  have hN1 : ∀ n, (1 : ℝ) ≤ (B n).s.card := fun n => by exact_mod_cast (B n).hs.card_pos
  have hlim := (far_tendsto_zero (fun n => ((B n).s.card : ℝ)) (fun n => (B n).kap) hN1 hκ hlog).const_mul
    (exp (5 * (r₀ : ℝ)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ENNReal.tendsto_ofReal hlim)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbud] with n hb
  have hC : Function.Injective ((D.A n)ᵀ).vecMul := fun x y hxy =>
    D.A_inj n (by simpa only [vecMul_transpose] using hxy)
  have h := (B n).prob_contrast_le (D.C.Sig_pd n 0 D.C.η₀) (fun θ => D.C.Sig_pd n θ.1 θ.2) (D.A n)ᵀ hC
    ((B n).kap / 2)
  simp only [transpose_transpose] at h
  have hr : ((m n - D.k n : ℕ) : ℝ) = r₀ := by have := D.card n; congr 1; omega
  rw [hr] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk : D.k n ≤ m n := by have := D.card n; omega
  have he := (B n).exponent_le hb hk
  calc ((B n).s.card : ℝ) * exp ((B n).kap / 2 / 2 + (D.k n) * (B n).δ / 4 + cA * (2 * (B n).K.card) * (B n).δ'
        + CA * (2 * (B n).K.card) * ((B n).ε + (B n).ε') ^ 2 - (B n).kap + 5 * r₀)
      ≤ (B n).s.card * exp (-(B n).kap / 4 + 5 * r₀) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)
    _ = exp (5 * r₀) * ((B n).s.card * exp (-(B n).kap / 4)) := by rw [exp_add]; ring


/-! ## `thm:far-U` from the block inputs -/

section FarU

open GaussianLean.Skeleton.LK

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {d : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {R : Rep q N d}

/-- **`thm:far-U`(a)** with the far bound derived from the block inputs of `cor:far` (`κₙ = (B n).kap`). -/
theorem far_U_a_blocks (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀) (fun θ => C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) :
    Tendsto (fun n => Pb X X.η₀ n {ω | ∃ θ ∈ A n, -((B n).kap / 2) ≤ X.L n θ.1 θ.2 ω}) atTop (𝓝 0) ∧
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel X.L (Pb X X.η₀) U H₁ S →
      Tendsto (fun n => Pb X X.η₀ n {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0) :=
  far_U_a hX h0 hM hAll hsub hA hκ (farDensProb_tendsto_of_blocks C B hbud hκ hlog) hη₁

/-- **`thm:far-U`(b)** with the far bound derived from the block inputs of `cor:far`. -/
theorem far_U_b_blocks (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    (hAm : AllMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀) (fun θ => C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) :=
  far_U_b hX h0 hM hAm hAll hsub hA hκ (farDensProb_tendsto_of_blocks C B hbud hκ hlog) hη₁ hS

/-- `κₙ → ∞` and `κₙ/2 - gₙ → ∞` from the setting rate `κₙ ≥ c e^{eLₙ}Lₙ^{-a}` and `gₙ ≤ A + BLₙ`. -/
lemma kap_half_sub_tendsto {κ g L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {c₁ e a A' B' : ℝ} (hc₁ : 0 < c₁)
    (he : 0 < e) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hrate : ∀ᶠ n in atTop, c₁ * exp (e * L n) * L n ^ (-a) ≤ κ n)
    (hg : ∀ᶠ n in atTop, g n ≤ A' + B' * L n) : Tendsto (fun n => κ n / 2 - g n) atTop atTop := by
  refine tendsto_sub_of_exp_lower (a := a) hL hA' hB' (half_pos hc₁) he ?_ hg
  filter_upwards [hrate] with n hn
  have : c₁ / 2 * exp (e * L n) * L n ^ (-a) = (c₁ * exp (e * L n) * L n ^ (-a)) / 2 := by ring
  rw [this]; linarith

lemma kap_tendsto {κ L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {c₁ e a : ℝ} (hc₁ : 0 < c₁) (he : 0 < e)
    (hrate : ∀ᶠ n in atTop, c₁ * exp (e * L n) * L n ^ (-a) ≤ κ n) : Tendsto κ atTop atTop :=
  tendsto_atTop_mono' atTop hrate (tendsto_exp_mul_rpow_atTop hL hc₁ he)

/-- **`thm:far-U`(d)** (posterior, mean known) with the far bound, the growth and the volume bound derived: the far
bound from the block inputs of `cor:far`; `κₙ/2 + log det Δₙ → ∞` from the setting rate `κₙ ≥ c e^{eLₙ}Lₙ^{-a}`
(`cor_far_budget_a/_b/_c`, input `hm`) and `log det Δₙ ≥ -(A + BLₙ)` (the paper's `Δ_{n,aa} ≥ n^{-C}` with
`log n ≤ A + BL`); `vol Uₙ ≤ C/det Δₙ` from `Uₙ = {Λₙ(θ - θ₀) : θ ∈ Θ}` (the centred coordinates
`u = Δₙ⁻¹(shear)(θ - θ₀)`, `|det Λₙ| = 1/det Δₙ`) and `vol Θ < ∞`. -/
theorem far_U_d_blocks (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    (hAm : AllMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀) (fun θ => C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {c₁ e a A' B' : ℝ} (hc₁ : 0 < c₁) (he : 0 < e) (hA' : 0 ≤ A')
    (hB' : 0 ≤ B') (hrate : ∀ᶠ n in atTop, c₁ * exp (e * L n) * L n ^ (-a) ≤ (B n).kap)
    {logdet : ℕ → ℝ} (hdet : ∀ᶠ n in atTop, -(A' + B' * L n) ≤ logdet n)
    (Θ : Set (Fin q → ℝ)) (hΘ : volume Θ ≠ ∞) (θ₀ : Fin q → ℝ) (Λ : ℕ → (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hΛ : ∀ n, |LinearMap.det (Λ n)| = exp (-logdet n)) (hU : ∀ n, U n = (fun θ => Λ n (θ - θ₀)) '' Θ)
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n)) :
    BvMAtTV X U H₁ := by
  have hκ := kap_tendsto hL hc₁ he hrate
  have ht : Tendsto (fun n => (B n).kap / 2 + logdet n) atTop atTop := by
    have := kap_half_sub_tendsto (g := fun n => -logdet n) hL hc₁ he hA' hB' hrate
      (by filter_upwards [hdet] with n hn; linarith)
    simpa only [sub_neg_eq_add] using this
  refine far_U_d hX h0 hM hAm hAll hA (farDensProb_tendsto_of_blocks C B hbud hκ hlog) ht hUm hUnm
    ⟨(volume Θ).toReal, Eventually.of_forall fun n => ?_⟩
  rw [hU n, volume_image_sub_linear, hΛ n, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΘ,
    mul_comm]

end FarU

section FarUMean

open GaussianLean.Skeleton.LK MLEJets.MeanE

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {r₀ : ℕ} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`thm:far-U`(c)** (unknown mean, REML and profile likelihood) on the concrete Gaussian experiment, with the far
bound of the contrasts derived (`lem:far-contrast` + `prop:far` along the sequence) from the **same** block inputs of
`cor:far` as (a), (b), (d); the paper's eigenvalue bracket of (c) (`heig`, `heig0`, eigenvalues in `[aₙ, bₙ]`,
`log(bₙ/aₙ) ≤ A + BLₙ`: `[n^{-C}, n^C]` with `log n ≤ A + BL`) and the setting rate `κₙ ≥ c e^{eLₙ}Lₙ^{-a}`. -/
theorem far_U_c_blocks (D : MeanData m q N r₀) {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hP : HypP Unear 𝒰 H H₁ D.C.η₀) (h : FinHyps D.C F V Unear 𝒰 H) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (D.C.Sig n 0 D.C.η₀) (fun θ => D.C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {c₁ e a' A' B' : ℝ} (hc₁ : 0 < c₁) (he : 0 < e) (hA' : 0 ≤ A')
    (hB' : 0 ≤ B') (hrate : ∀ᶠ n in atTop, c₁ * exp (e * L n) * L n ^ (-a') ≤ (B n).kap)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (heig : ∀ n, ∀ θ ∈ A n, ∀ x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (hlogab : ∀ᶠ n in atTop, Real.log (b n / a n) ≤ A' + B' * L n)
    (ξ : Fin r₀ → ℝ) {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (hG : G ∈ ({D.LA, D.Lpr} : Set _))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S) :
    ConvP (fun n => D.Pξ n ξ)
      (fun n y => ‖(S n y).1 - (D.C.toExper.Γ n D.C.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.η₀ (y - D.meanVec n ξ)‖) := by
  have hκ := kap_tendsto hL hc₁ he hrate
  have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
  have hκ' : Tendsto (fun n => (B n).kap / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop :=
    kap_half_sub_tendsto (g := fun n => (r₀ / 2 : ℝ) * Real.log (b n / a n)) hL hc₁ he (mul_nonneg hr hA')
      (mul_nonneg hr hB') hrate (by
        filter_upwards [hlogab] with n hn
        have := mul_le_mul_of_nonneg_left hn hr
        linarith)
  exact D.far_U_c_concrete hP h hsub hA (farDensProb_contrast_tendsto_of_blocks D B hbud hκ hlog) ha hab heig heig0
    hκ' ξ hG hS

end FarUMean

end MLEJets.FarBlocks
