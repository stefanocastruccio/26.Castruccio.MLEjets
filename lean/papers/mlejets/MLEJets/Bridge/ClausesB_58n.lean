import AsymptoticStats.SymmetricIID
import GaussianLean.Densities.GaussDensAffinity
import GaussianLean.Densities.GaussianAffinity
import GaussianLean.Densities.LoewnerBrackets
import GaussianLean.Elementary.LogCosh
import GaussianLean.Elementary.PiLpTransfer
import GaussianLean.Elementary.ScalarOrders
import GaussianLean.Fourier.ChristoffelPeriodic
import GaussianLean.Fourier.Tiling
import GaussianLean.Lattice.AnnulusCells
import GaussianLean.Lattice.Bathtub
import GaussianLean.Lattice.BoxCells
import GaussianLean.Lattice.BoxIdxCard
import GaussianLean.Lattice.Folding
import GaussianLean.Lattice.FoldingEuclid
import GaussianLean.Lattice.FoldingGeneral
import GaussianLean.Lattice.GridGeometry
import GaussianLean.Lattice.PSeries
import GaussianLean.Poisson.Euclidean
import GaussianLean.Tapers.CubeExponentials
import GaussianLean.Tapers.DiscreteTaperBounds
import GaussianLean.Tapers.Fourier
import GaussianLean.Tapers.GridAliasing
import GaussianLean.Tapers.GridCovariance
import GaussianLean.Tapers.GridNorms
import GaussianLean.Tapers.GridSlowVariation
import GaussianLean.Tapers.GridTaperBounds
import GaussianLean.Tapers.Spectral
import GaussianLean.Traces.DesignInfoMeasurable
import GaussianLean.Traces.DesignInfoSet
import GaussianLean.Traces.DesignMeasureBounds
import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.Traces.DesignRates
import GaussianLean.Traces.GramBessel
import MLEJets.AffinityEigen
import MLEJets.Bridge.ComposePart3Env
import MLEJets.Bridge.ComposePart3Local
import MLEJets.Bridge.ConcreteP3
import MLEJets.Bridge.FarBrackets_56c
import MLEJets.Bridge.FarCore_56c
import MLEJets.Bridge.FarSetting_56c
import MLEJets.Bridge.GridCls_58n
import MLEJets.Bridge.GridUnif_58b
import MLEJets.Bridge.IdentifyExper
import MLEJets.Bridge.NlBetaExtend51r
import MLEJets.Bridge.NlBetaQumleLocal51s
import MLEJets.Bridge.NuggetFold_56d
import MLEJets.Bridge.P1CorVerifyDQumlePaper
import MLEJets.Bridge.P1L2Lik
import MLEJets.Bridge.P1L2VerifyLink
import MLEJets.Bridge.P1PropQumle51k
import MLEJets.Bridge.P3CovFolded
import MLEJets.Bridge.P3FoldCovAB
import MLEJets.Bridge.P3InfoABClosed
import MLEJets.Bridge.P3InfoEnv
import MLEJets.Bridge.P3InfoFoldedEnv
import MLEJets.Bridge.Part3ElemInputs
import MLEJets.FarDensity
import MLEJets.GridEnvelopes
import MLEJets.GridTaper.FoldGridHyp
import MLEJets.GridTaper.PcLower
import MLEJets.GridTaper.PcLowerConstruction
import MLEJets.GridTaper.PcLowerGrad
import MLEJets.GridTaper.TaperGrad
import MLEJets.GridTaper.TaperLemma
import MLEJets.GridTaper.TraceLower
import MLEJets.LowerHilbertMatern
import MLEJets.LowerPaper
import MLEJets.LowerShells
import MLEJets.LowerTraceLink
import MLEJets.MaternConcrete
import MLEJets.MaternWitness
import MLEJets.NlBetaFamily
import MLEJets.NlBetaNoiseless
import MLEJets.NlBetaQuBall
import MLEJets.NlBetaQuDecomp
import MLEJets.NlBetaQuEnvR
import MLEJets.NlBetaQuFar
import MLEJets.NlBetaQuGradW
import MLEJets.NlBetaQuNear
import MLEJets.NlBetaQuNuis51o
import MLEJets.NlNoiseBoundary
import MLEJets.Partials19c
import MLEJets.PropFar
import MLEJets.RandomDesignF
import MLEJets.RandomDesignInfo
import MLEJets.RandomDesigns
import MLEJets.RatesPaper
import MLEJets.Skeleton.Part2
import MLEJets.Skeleton.Part3
import MLEJets.Skeleton.Tools
import MLEJets.TVSumPower
/-! (see `VERIFICATION.md`) -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section

section PartA
open MeasureTheory Filter Topology Set Matrix GaussianLean Real
open scoped ENNReal
namespace RvKB
open GaussianLean.Density (posDef_mul_mul_transpose)
open MLEJets.Far56c (gaussDens_pos)

/-! ## `gd-cor:universal`, last sentence -/
section Universal
open MLEJets.Part1Lower
/-- The Matérn range in `d = 4`, EVERY domain and EVERY design with `ass:design`: information and efficient information are
`|D|β² log n/(64π²){1+o(1)}`. -/
theorem gd_cor_universal_matern {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) (x : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ n, Function.Injective (x n)) {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D)
    (hdes : AssDesign D x) :
    let C := maternP1 hα hβ id x
    let I := C.toCovData hx (fun _ u _ ω => maternFam_pos hα β u ω) (maternDrE α β)
    let κ := (volume (closure D)).toReal * β ^ 2 / (64 * Real.pi ^ 2)
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => I.infoField n 0 C.η0 0 0 / Real.log n) atTop (𝓝 κ) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) 0 / Real.log n) atTop (𝓝 κ) := by
  intro C I κ
  have hβ0 : 0 < β := by linarith
  have H := gd_cor_universal_paper (d := 4) (by norm_num) 0 (maternBoundaryScore hα hβ0) (by positivity)
    (maternScore_even α β) C (maternBoundaryDensity (d := 4) hα (by push_cast; linarith))
    (maternDens_even α β) hx (fun _ u _ ω => maternFam_pos hα β u ω)
    (DrE := maternDrE α β) (fun n u η ω => (maternG_diff hα β ω u).hasFDerivAt)
    (fun n η a => by
      have : (fun ω => maternDrE α β n 0 η ω (Pi.single a 1)) = maternScore α β a :=
        funext fun ω => maternDrE_zero hα β n η a ω
      rw [this]; exact maternScore_measurable α β a)
    (fun n η a => maternDrE_dom hα hβ n η a) (fun n b ω => maternDrE_zero hα β n C.η0 b ω)
    hD hfr hvol (fun n => rfl) hxD hdes
  have hκ : (volume (closure D)).toReal * β ^ 2 * Vd 4 / (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4) = κ := by
    rw [Vd_four]; simp only [κ]; field_simp; ring
  simp only [hκ] at H
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1⟩
end Universal

/-! ## `lem:nlaffinity` and `prop:far` -/
section Far
open Finset

variable {n : ℕ}

/-- `lem:nlaffinity`, both inequalities, with `Φ_±` written through the generalized eigenvalues `μ` of the two blocks (`B A₀ Bᵀ = I`,
`B A_g Bᵀ = diag μ`, so the `μ_i` are the eigenvalues of `A₀⁻¹A_g`; such `B` exist, `FarBlock.exists_diag`):
`𝒜 ≤ exp{-½(Φ₊+Φ₋)}` and `½(Φ₊+Φ₋) ≥ c_A ∑_k min{x_k²,1} - C_A m ε̄²`. -/
theorem nlaffinity_full {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} {ε ε' : ℝ} (hS₀ : S₀.PosDef) (hSp : (Ssig + Sn).PosDef)
    (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20) (bp bm : FarBlock S₀ Ssig Sn ε ε')
    (hplus : ∀ i, bp.d₀ i ≤ exp 1 * bp.dg i) (hminus : ∀ j, bm.dg j ≤ exp (-1) * bm.d₀ j)
    {κ : Type*} [DecidableEq κ] (K : Finset κ) (x : κ → ℝ) (kp : Fin bp.m → κ) (km : Fin bm.m → κ)
    (hkp : ∀ i, kp i ∈ K) (hkm : ∀ j, km j ∈ K)
    (hcard : ∀ k ∈ K, (univ.filter fun i => kp i = k).card + (univ.filter fun j => km j = k).card = 2)
    (hx : ∀ i, Real.log (bp.dg i / bp.d₀ i) = x (kp i))
    (Bp : Matrix (Fin bp.m) (Fin bp.m) ℝ) (Bm : Matrix (Fin bm.m) (Fin bm.m) ℝ) (hBp : IsUnit Bp) (hBm : IsUnit Bm)
    (mup : Fin bp.m → ℝ) (mum : Fin bm.m → ℝ) (hmup : ∀ i, 0 < mup i) (hmum : ∀ i, 0 < mum i)
    (hp0 : Bp * (bp.W * S₀ * bp.Wᵀ) * Bpᵀ = 1) (hm0 : Bm * (bm.W * S₀ * bm.Wᵀ) * Bmᵀ = 1)
    (hpg : Bp * (bp.W * Ssig * bp.Wᵀ + bp.W * Sn * bp.Wᵀ) * Bpᵀ = diagonal mup)
    (hmg : Bm * (bm.W * Ssig * bm.Wᵀ + bm.W * Sn * bm.Wᵀ) * Bmᵀ = diagonal mum) :
    let Φp := (1 / 2) * ∑ i, min (zeta (Real.log (mup i))) 1
    let Φm := (1 / 2) * ∑ i, min (zeta (Real.log (mum i))) 1
    ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (exp (-((1 / 2) * (Φp + Φm)))) ∧
      (1 / 2) * min (1 / 18) (zeta (1 / 2)) * ∑ k ∈ K, min (x k ^ 2) 1 - (81 / 32) * (2 * K.card) * (ε + ε') ^ 2 ≤
        (1 / 2) * (Φp + Φm) := by
  intro Φp Φm
  have hApos : ∀ (bb : FarBlock S₀ Ssig Sn ε ε'), (bb.W * (Ssig + Sn) * bb.Wᵀ) =
      bb.W * Ssig * bb.Wᵀ + bb.W * Sn * bb.Wᵀ := fun bb => by rw [Matrix.mul_add, Matrix.add_mul]
  have Ap : ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-Φp)) := by
    refine (lintegral_sqrt_gaussDens_le hS₀ hSp bp.W bp.hW).trans (ENNReal.ofReal_le_ofReal ?_)
    exact affinityDet_le_exp_Phi _ _ Bp (posDef_mul_mul_transpose hS₀ bp.hW) (posDef_mul_mul_transpose hSp bp.hW)
      mup hmup hp0 (by rw [hApos]; exact hpg)
  have Am : ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-Φm)) := by
    refine (lintegral_sqrt_gaussDens_le hS₀ hSp bm.W bm.hW).trans (ENNReal.ofReal_le_ofReal ?_)
    exact affinityDet_le_exp_Phi _ _ Bm (posDef_mul_mul_transpose hS₀ bm.hW) (posDef_mul_mul_transpose hSp bm.hW)
      mum hmum hm0 (by rw [hApos]; exact hmg)
  have hp := nlaffinity_plus _ _ _ Bp hBp mup bp.d₀ bp.dg ε ε' h0 h0' (by linarith) bp.hd₀ bp.hdg hplus hmup hp0
    hpg bp.hA₀u bp.hA₀l bp.hsu bp.hsl bp.hn0 bp.hn
  have hm := (nlaffinity_minus _ _ _ Bm hBm mum bm.d₀ bm.dg ε ε' h0 h0' hε bm.hd₀ hminus hmum hm0 hmg bm.hA₀l
    bm.hsu bm.hn).2
  have hc := nlaffinity Φp Φm (ε + ε') (fun i => Real.log (bp.dg i / bp.d₀ i)) (fun j => x (km j)) hp hm
  have hsum := sum_comp_labels K kp km hkp hkm hcard fun k => min (x k ^ 2) 1
  have hone := sum_comp_labels K kp km hkp hkm hcard fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hone
  constructor
  · have hmin : min (exp (-Φp)) (exp (-Φm)) ≤ exp (-((1 / 2) * (Φp + Φm))) := by
      rcases le_total Φp Φm with h | h
      · exact (min_le_right _ _).trans (exp_le_exp.2 (by linarith))
      · exact (min_le_left _ _).trans (exp_le_exp.2 (by linarith))
    refine (le_min Ap Am).trans ?_
    rw [← ENNReal.ofReal_min]
    exact ENNReal.ofReal_le_ofReal hmin
  · simp only [hx] at hc
    rw [hsum, hone] at hc
    linarith

/-- The hypotheses (FR1)-(FR3) of `prop:far` at one `n` (those of `prop_far_of_blocks`), with the parameter set `𝒫`, the truth `p₀ ∈ 𝒫`
and `ε̄ ≤ 1/20`. -/
structure FarH (Θ ι κ : Type) [DecidableEq κ] (n : ℕ) where
  P : Set Θ
  p₀ : Θ
  hp₀ : p₀ ∈ P
  Θfar : Set Θ
  hfar : Θfar ⊆ P
  s : Finset ι
  hs : s.Nonempty
  cube : ι → Set Θ
  hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q
  Sig : Θ → Matrix (Fin n) (Fin n) ℝ
  Sm : ι → Matrix (Fin n) (Fin n) ℝ
  Ssig : ι → Matrix (Fin n) (Fin n) ℝ
  Sn : ι → Matrix (Fin n) (Fin n) ℝ
  hSig : ∀ θ, (Sig θ).PosDef
  hSm : ∀ Q, (Sm Q).PosDef
  hSp : ∀ Q, (Ssig Q + Sn Q).PosDef
  (δ δ' ε ε' c₀ L : ℝ)
  h0 : 0 ≤ ε
  h0' : 0 ≤ ε'
  hε : ε + ε' ≤ 1 / 20
  hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef
  hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Ssig Q + Sn Q - Sig θ).PosSemidef
  hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - (Ssig Q + Sn Q)).PosSemidef
  K : Finset κ
  (xp xc : ι → κ → ℝ)
  hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ'
  hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1
  bp : (Q : ι) → FarBlock (Sig p₀) (Ssig Q) (Sn Q) ε ε'
  bm : (Q : ι) → FarBlock (Sig p₀) (Ssig Q) (Sn Q) ε ε'
  hplus : ∀ Q ∈ s, ∀ i, (bp Q).d₀ i ≤ exp 1 * (bp Q).dg i
  hminus : ∀ Q ∈ s, ∀ j, (bm Q).dg j ≤ exp (-1) * (bm Q).d₀ j
  kp : (Q : ι) → Fin (bp Q).m → κ
  km : (Q : ι) → Fin (bm Q).m → κ
  hkp : ∀ Q ∈ s, ∀ i, kp Q i ∈ K
  hkm : ∀ Q ∈ s, ∀ j, km Q j ∈ K
  hcard : ∀ Q ∈ s, ∀ k ∈ K, (univ.filter fun i => kp Q i = k).card + (univ.filter fun j => km Q j = k).card = 2
  hx : ∀ Q ∈ s, ∀ i, Real.log ((bp Q).dg i / (bp Q).d₀ i) = xp Q (kp Q i)

namespace FarH
variable {Θ ι κ : Type} [DecidableEq κ] (F : FarH Θ ι κ n)

/-- `P_{p₀}`. -/
def P0 : Measure (Fin n → ℝ) := volume.withDensity fun x => ENNReal.ofReal (gaussDens (F.Sig F.p₀) x)
/-- `L_n(p) = log(dP_p/dP_{p₀})(Y)`. -/
def L_n (p : Θ) (y : Fin n → ℝ) : ℝ := Real.log (gaussDens (F.Sig p) y / gaussDens (F.Sig F.p₀) y)
/-- `{sup_{far} L_n ≥ -t}`, written with densities: `sup_far φ_p ≥ e^{-t}φ_{p₀}`. -/
def ev (t : ℝ) : Set (Fin n → ℝ) := {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens (F.Sig F.p₀) x) ≤
  ⨆ θ ∈ F.Θfar, ENNReal.ofReal (gaussDens (F.Sig θ) x)}
def cA : ℝ := (1 / 2) * min (1 / 18) (zeta (1 / 2))
/-- `κ_n = c_Ac₀mL⁻²`, `m = 2#𝒦`. -/
def kap : ℝ := cA * F.c₀ * (2 * F.K.card) / F.L ^ 2
/-- `¼nδ_n + c_Amδ'_n + C_Amε̄²`, `C_A = 81/32`. -/
def bud : ℝ := n * F.δ / 4 + cA * (2 * F.K.card) * F.δ' + (81 / 32) * (2 * F.K.card) * (F.ε + F.ε') ^ 2

/-- `eq:far-main`. -/
theorem main (t : ℝ) : F.P0 (F.ev t) ≤ ENNReal.ofReal (F.s.card * exp (t / 2 + F.bud - F.kap)) := by
  have := prop_far_of_blocks F.s F.hs F.Θfar F.cube F.hcover (F.Sig F.p₀) F.Sig F.Sm F.Ssig F.Sn (F.hSig _) F.hSig F.hSm F.hSp
    F.δ F.δ' F.ε F.ε' F.c₀ F.L t F.h0 F.h0' F.hε F.hbr1 F.hbr2 F.hbrδ F.K F.xp F.xc F.hδ' F.hsep F.bp F.bm F.hplus F.hminus
    F.kp F.km F.hkp F.hkm F.hcard F.hx
  refine this.trans (le_of_eq ?_)
  congr 3; simp only [bud, kap, cA]; ring

theorem main_kap (h : F.bud ≤ F.kap / 2) (t : ℝ) : F.P0 (F.ev t) ≤ ENNReal.ofReal (F.s.card * exp (t / 2 - F.kap / 2)) :=
  (F.main t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _)))

theorem main_quarter (h : F.bud ≤ F.kap / 2) : F.P0 (F.ev (F.kap / 2)) ≤ ENNReal.ofReal (F.s.card * exp (-F.kap / 4)) :=
  (F.main_kap h _).trans (le_of_eq (by congr 3; ring))

theorem ev_mono {t t' : ℝ} (h : t ≤ t') : F.ev t ⊆ F.ev t' := fun x hx => by
  unfold ev at hx ⊢
  rw [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans ?_ hx
  gcongr

/-- `L_n(p) ≥ -t` at one far `p` puts `y` in the event. -/
theorem mem_ev_of {t : ℝ} {p : Θ} (hp : p ∈ F.Θfar) {y : Fin n → ℝ} (h : -t ≤ F.L_n p y) : y ∈ F.ev t := by
  have h0 := gaussDens_pos (F.hSig F.p₀) y
  have h1 := gaussDens_pos (F.hSig p) y
  have h2 : exp (-t) * gaussDens (F.Sig F.p₀) y ≤ gaussDens (F.Sig p) y := by
    have := (Real.le_log_iff_exp_le (div_pos h1 h0)).1 h
    rwa [le_div_iff₀ h0] at this
  unfold ev
  rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_mul (exp_pos _).le]
  exact (ENNReal.ofReal_le_ofReal h2).trans (le_iSup₂ (f := fun θ (_ : θ ∈ F.Θfar) => ENNReal.ofReal (gaussDens (F.Sig θ) y)) p hp)

/-- `y` for which some maximiser of `L_n` over `𝒫` lies in `𝒫_far`. -/
def badMax : Set (Fin n → ℝ) := {y | ∃ p ∈ F.Θfar, ∀ p' ∈ F.P, F.L_n p' y ≤ F.L_n p y}

theorem badMax_sub : F.badMax ⊆ F.ev 0 := by
  rintro y ⟨p, hp, h⟩
  refine F.mem_ev_of hp ?_
  have := h F.p₀ F.hp₀
  rwa [L_n, div_self (gaussDens_pos (F.hSig _) y).ne', Real.log_one, ← neg_zero] at this
end FarH

/-- **`prop:far`, all of it** (`eq:far-main` is `FarH.main`). Along `ν ↦ F ν` with `bud ≤ κ/2`: the bound `𝒩e^{t/2-κ/2}`; and if `κ → ∞`,
`log 𝒩 = o(κ)`, then `P(sup_far L ≥ -κ/2) ≤ 𝒩e^{-κ/4} → 0`, with probability tending to one every maximiser over `𝒫` lies outside
`𝒫_far`, and `P(sup_far L ≥ -M) → 0` for every `M`. -/
theorem prop_far_full {Θ ι κ : Type} [DecidableEq κ] {dim : ℕ → ℕ} (F : ∀ ν, FarH Θ ι κ (dim ν)) :
    (∀ ν t, (F ν).P0 ((F ν).ev t) ≤ ENNReal.ofReal ((F ν).s.card * exp (t / 2 + (F ν).bud - (F ν).kap))) ∧
    ((∀ᶠ ν in atTop, (F ν).bud ≤ (F ν).kap / 2) →
      (∀ᶠ ν in atTop, ∀ t, (F ν).P0 ((F ν).ev t) ≤ ENNReal.ofReal ((F ν).s.card * exp (t / 2 - (F ν).kap / 2))) ∧
      (Tendsto (fun ν => (F ν).kap) atTop atTop →
        Tendsto (fun ν => Real.log ((F ν).s.card) / (F ν).kap) atTop (𝓝 0) →
        (∀ᶠ ν in atTop, (F ν).P0 ((F ν).ev ((F ν).kap / 2)) ≤ ENNReal.ofReal ((F ν).s.card * exp (-(F ν).kap / 4))) ∧
        Tendsto (fun ν => ((F ν).s.card : ℝ) * exp (-(F ν).kap / 4)) atTop (𝓝 0) ∧
        Tendsto (fun ν => (F ν).P0 (F ν).badMax) atTop (𝓝 0) ∧
        ∀ M : ℝ, Tendsto (fun ν => (F ν).P0 ((F ν).ev M)) atTop (𝓝 0))) := by
  refine ⟨fun ν t => (F ν).main t, fun hb => ⟨hb.mono fun ν h t => (F ν).main_kap h t, fun hk hN => ?_⟩⟩
  have hlim : Tendsto (fun ν => ((F ν).s.card : ℝ) * exp (-(F ν).kap / 4)) atTop (𝓝 0) :=
    far_tendsto_zero (fun ν => ((F ν).s.card : ℝ)) (fun ν => (F ν).kap)
      (fun ν => by exact_mod_cast (F ν).hs.card_pos) hk hN
  have hlim' : Tendsto (fun ν => ENNReal.ofReal (((F ν).s.card : ℝ) * exp (-(F ν).kap / 4))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  have hM : ∀ M : ℝ, Tendsto (fun ν => (F ν).P0 ((F ν).ev M)) atTop (𝓝 0) := fun M =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (Eventually.of_forall fun _ => zero_le) (by
      filter_upwards [hb, hk.eventually_ge_atTop (2 * M)] with ν h1 h2
      exact (measure_mono ((F ν).ev_mono (by linarith))).trans ((F ν).main_quarter h1))
  refine ⟨hb.mono fun ν h => (F ν).main_quarter h, hlim, ?_, hM⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM 0) (fun _ => zero_le) fun ν => measure_mono (F ν).badMax_sub
end Far

/-! ## `lem:nlbrackets` -/
section NlBr
open MLEJets.Far56c
variable {d q : ℕ}

/-- **`lem:nlbrackets`** in the setting of `sec:far-brackets`: noise variance (coordinate `a`) at least `σ_lo > 0` at the centre, cube of side
`ρ ≥ n^{-C_ρ}`, any design. (FR1) on the cube: `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q`, `Σ⁺_Q ≤ e^{C'ρ log n}Σ⁻_Q` (`δ_n = C'ρ log n`), and
`|log f⁺_Q(k) - log f_{p_Q}(k)| ≤ C'ρ log n` for `|k| ≤ n` (`δ'_n`). `C'`, `n₀` come before the family, the cube and the design. -/
theorem nlbrackets_paper [NeZero d] (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo) {σlo : ℝ} (hσ : 0 < σlo) :
    ∃ ρ₀ > (0 : ℝ), ∀ Cρ : ℝ, ∃ C' > (0 : ℝ), ∃ n₀ : ℕ, ∀ (a : Fin q) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ (some a) P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → MLEJets.Far56c.cube pQ ρ ⊆ P' → σlo ≤ pQ a →
      ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (-Cρ) ≤ ρ → ∀ t : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ p ∈ MLEJets.Far56c.cube pQ ρ, (SigP (some a) f t p - SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
          (SigBr (some a) f t pQ (C4 q C * ρ) ρ - SigP (some a) f t p).PosSemidef) ∧
        (exp (C' * ρ * Real.log n) • SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ) - SigBr (some a) f t pQ (C4 q C * ρ) ρ).PosSemidef ∧
        (SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ)).PosDef ∧
        ∀ k : EuclideanSpace ℝ (Fin d), ‖k‖ ≤ n → |Real.log (br f pQ (C4 q C * ρ) k) - Real.log (f pQ k)| ≤ C' * ρ * Real.log n := by
  obtain ⟨r1, h1, c₁, -, C₁, -, H1⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨r2, h2, H2⟩ := far_brackets_iii_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ hσ
  obtain ⟨r3, h3, H3⟩ := far_brackets_iii_noise_56c (d := d) (βhi := βhi) iβ hc hC hβ hσ
  refine ⟨min r1 (min r2 r3), lt_min h1 (lt_min h2 h3), fun Cρ => ?_⟩
  obtain ⟨C', hC', n2, H2⟩ := H2 Cρ 1
  obtain ⟨n3, H3⟩ := H3 1 one_pos
  refine ⟨C', hC', max n2 n3, fun a P' f S pQ ρ hρ hρ0 hQ hs n hn hnρ t => ?_⟩
  have l1 := hρ0.trans (min_le_left _ _)
  have l2 := (hρ0.trans (min_le_right _ _)).trans (min_le_left _ _)
  have l3 := (hρ0.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsa : ∀ b, some a = some b → σlo ≤ pQ b := fun b hb => by cases hb; exact hs
  exact ⟨(H1 _ P' f S pQ ρ hρ l1 hQ).2.1 n t, H2 _ P' f S pQ ρ hρ l2 hQ hsa n ((le_max_left _ _).trans hn) hnρ t
    (H3 _ P' f S pQ ρ hρ l3 hQ ⟨a, rfl, hs⟩ n ((le_max_right _ _).trans hn) t)⟩
end NlBr

/-! ## `lem:pc-env` -/
section PcEnv
open MLEJets MLEJets.Bridge
variable {q r d : ℕ}
/-- **`lem:pc-env`**: Assumptions A-B (`P3FoldModelAB`, `γ_a ≤ d/2`) and the first part of Assumption C (`hC1`), `h → 0`: `(m_{γ_a}, Δ_{h,aa})`,
`Δ_{h,aa} = J_{h,aa}^{-1/2}`, is an envelope system. -/
theorem pc_env_paper (M : P3FoldModelAB q r d) (hd : 1 ≤ d) (hγ : ∀ a, 2 * M.γ a ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) {cD : ℝ} (hcD : 0 < cD)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a) (a : Fin q) :
    (∀ n, 0 < M.Jmat cD n a a ∧ (M.withJNorm cD).Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2)) ∧
    GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => (M.withJNorm cD).Δ n a) (d / 2) := by
  obtain ⟨C, hC⟩ := hC1
  have hI : ∀ n, 0 < ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 := fun n =>
    lt_of_lt_of_le (by have := M.hh n; have := pi_pos; positivity) (integral_mEnv_sq_lower hd (M.hh n) (M.hh1 n) (M.hAB.γ_nonneg a))
  have hJ0 : ∀ n, 0 ≤ M.Jmat cD n a a := fun n => by
    have : 0 ≤ ∫ ω in gridCube (d := d) (M.h n) 0, M.sym0 n a ω * M.sym0 n a ω := integral_nonneg fun ω => mul_self_nonneg _
    show 0 ≤ cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.sym0 n a ω * M.sym0 n a ω
    positivity
  have hJ : ∀ n, 0 < M.Jmat cD n a a := fun n => (hJ0 n).lt_of_ne fun h => by
    have := (hI n).trans_le (hC n a); rw [← h, mul_zero] at this; exact lt_irrefl _ this
  have hΔ : ∀ n, (M.withJNorm cD).Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2) := fun n => by
    show M.normD cD n a = _
    unfold P3FoldModelAB.normD; exact ite_eq_left (hJ n)
  refine ⟨fun n => ⟨hJ n, hΔ n⟩, pc_env (C := C) hd (M.hAB.γ_nonneg a) (by linarith [hγ a]) M.hh M.hh1
    (fun n => by rw [hΔ n]; exact rpow_pos_of_pos (hJ n) _) (fun n => ?_)
    (tendsto_integral_mEnv_sq hd (M.hAB.γ_nonneg a) (hγ a) M.hh M.hh1 h0)⟩
  have e : (M.withJNorm cD).Δ n a ^ 2 = (M.Jmat cD n a a)⁻¹ := by
    rw [hΔ n, ← rpow_natCast, ← rpow_mul (hJ n).le, show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [e, inv_mul_le_iff₀ (hJ n), mul_comm]
  exact hC n a
end PcEnv

end RvKB
end PartA

section PartB
namespace RvKB

/-! ## `prop:random`(d) for a set of nuisance coordinates -/
section Random
universe u
open MeasureTheory Filter Topology ProbabilityTheory GaussianLean AsymptoticStats MLEJets.RandomDesigns MLEJets.RandomDesignInfo
  MLEJets.RandomDesignF Metric Module Matrix
open scoped ENNReal
variable {d q : ℕ}

/-- The score `∑_a w_a s_a`. -/
def scW (sc : Fin q → Freq d → ℝ) (w : Fin q → ℝ) (ω : Freq d) : ℝ := ∑ a, w a * sc a ω

/-- `I^eff_S(θ_j) = inf{wᵀI_Sw : w_j = 1}` in the model with scores `s_1,…,s_q` (`θ_j` and the other coordinates estimated); `wᵀI_Sw` is the
information `infoSet` of the score `∑_a w_as_a`. -/
def effN (f : Freq d → ℝ) (sc : Fin q → Freq d → ℝ) (j : Fin q) (S : Finset (Freq d)) : ℝ :=
  ⨅ w : {w : Fin q → ℝ // w j = 1}, infoSet volume f (scW sc w.1) S

lemma continuous_info {f : Freq d → ℝ} (hfi : Integrable f) (hf0 : ∀ ω, 0 < f ω) {sc : Fin q → Freq d → ℝ} (hsm : ∀ a, Measurable (sc a)) {B : ℝ}
    (hsb : ∀ a ω, |sc a ω| ≤ B) (S : Finset (Freq d)) : Continuous fun w : Fin q → ℝ => infoSet volume f (scW sc w) S := by
  have hint : ∀ a, Integrable (fun ω => sc a ω * f ω) := fun a =>
    hfi.bdd_mul (hsm a).aestronglyMeasurable (Eventually.of_forall fun ω => by simpa using hsb a ω)
  have e : ∀ w : Fin q → ℝ, specCov volume (enumF S) (fun ω => scW sc w ω * f ω) =
      ∑ a, w a • specCov volume (enumF S) (fun ω => sc a ω * f ω) := by
    intro w; ext i k
    simp only [specCov, scW, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · intro a _
      refine Integrable.const_mul ?_ _
      refine (hint a).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  unfold infoSet infoFin
  simp only [e]
  have hc : Continuous fun w : Fin q → ℝ => ∑ a, w a • specCov volume (enumF S) (fun ω => sc a ω * f ω) :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).smul continuous_const
  exact continuous_const.mul (((continuous_const.matrix_mul hc).matrix_mul continuous_const).matrix_mul hc).matrix_trace

/-- The rational directions with `w_j = 1`. -/
def ratW (j : Fin q) (r : Fin q → ℚ) : {w : Fin q → ℝ // w j = 1} := ⟨Function.update (fun a => (r a : ℝ)) j 1, by simp⟩

lemma effN_eq_rat {f : Freq d → ℝ} (hfi : Integrable f) (hf0 : ∀ ω, 0 < f ω) {sc : Fin q → Freq d → ℝ} (hsm : ∀ a, Measurable (sc a)) {B : ℝ}
    (hsb : ∀ a ω, |sc a ω| ≤ B) (j : Fin q) (S : Finset (Freq d)) (hnn : ∀ w : Fin q → ℝ, 0 ≤ infoSet volume f (scW sc w) S) :
    effN f sc j S = ⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S := by
  have : Nonempty {w : Fin q → ℝ // w j = 1} := ⟨ratW j 0⟩
  have b1 : BddBelow (Set.range fun w : {w : Fin q → ℝ // w j = 1} => infoSet volume f (scW sc w.1) S) := ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn _⟩
  have b2 : BddBelow (Set.range fun r : Fin q → ℚ => infoSet volume f (scW sc (ratW j r).1) S) := ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn _⟩
  refine le_antisymm (le_ciInf fun r => ciInf_le b1 (ratW j r)) (le_ciInf fun w => ?_)
  have hcont : Continuous fun c : Fin q → ℝ => infoSet volume f (scW sc (Function.update c j 1)) S :=
    (continuous_info hfi hf0 hsm hsb S).comp (continuous_id.update j continuous_const)
  have hdense : DenseRange fun (r : Fin q → ℚ) (a : Fin q) => ((r a : ℚ) : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hcl : IsClosed {c : Fin q → ℝ | (⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S) ≤ infoSet volume f (scW sc (Function.update c j 1)) S} :=
    isClosed_le continuous_const hcont
  have hall := hdense.induction_on (p := fun c : Fin q → ℝ => (⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S) ≤
    infoSet volume f (scW sc (Function.update c j 1)) S) w.1 hcl (fun r => ciInf_le b2 r)
  have e : Function.update w.1 j 1 = w.1 := by
    funext a; by_cases h : a = j
    · subst h; simp [w.2]
    · simp [h]
  rwa [e] at hall

/-- **`prop:random`(d) for a set of coordinates estimated**: scores `s_1,…,s_q` bounded and measurable, `|s_j| ≤ B(1+|ω|)^{-γ}`, i.i.d. points of `D` with
atomless law: `limsup` and `liminf` of `n^{-α}I^eff_{T_n}(θ_j)` are a.s. constants in `[0,M]`, `M` the constant of (a). -/
theorem random_d_nuisance [Nontrivial (Freq d)] {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF Mr : ℝ) (hCF : 0 ≤ CF) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hγd : 2 * γ < finrank ℝ (Freq d)) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Freq d → ℝ) (q : ℕ) (sc : Fin q → Freq d → ℝ) (j : Fin q), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ Mr * f (ω - ζ)) → (∀ a, Measurable (sc a)) →
      (∀ ω, |sc j ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) → (∃ B', ∀ a ω, |sc a ω| ≤ B') →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → Freq d),
      (∀ i, Measurable (U i)) → iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
      (∀ i ω, U i ω ∈ D) → (∀ x, P (U 0 ⁻¹' {x}) = 0) →
      let α := 1 - 2 * γ / finrank ℝ (Freq d)
      let G := ofFinset (effN f sc j)
      (∀ n ω, 0 ≤ G (Tn U n ω) / (n : ℝ) ^ α ∧ G (Tn U n ω) / (n : ℝ) ^ α ≤ M) ∧
      (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) := by
  obtain ⟨M, hM, H⟩ := prop_random_F.{u, u, u} hD CF Mr hCF hγ hγd hB
  refine ⟨M, hM, fun f q sc j hf0 hfe hfm hfi hr hsm hsj ⟨B', hB'⟩ Ω _ P _ U hUm hind hid hUD hat => ?_⟩
  intro α G
  have hw : ∀ w : Fin q → ℝ, DesignHyp volume f (scW sc w) (∑ a, |w a| * B') := fun w =>
    designHyp_freq hf0 hfi (Finset.measurable_sum _ fun a _ => (hsm a).const_mul _) fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB' a ω) (abs_nonneg _)
  have hnn : ∀ S (w : Fin q → ℝ), 0 ≤ infoSet volume f (scW sc w) S := fun S w => infoSet_nonneg (hw w) S
  have hbd : ∀ S, BddBelow (Set.range fun w : {w : Fin q → ℝ // w j = 1} => infoSet volume f (scW sc w.1) S) := fun S =>
    ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn S _⟩
  have hne : Nonempty {w : Fin q → ℝ // w j = 1} := ⟨ratW j 0⟩
  have h1 : scW sc (Pi.single j 1) = sc j := by
    funext ω; simp [scW, Pi.single_apply]
  have hG : ∀ S, 0 ≤ G S ∧ G S ≤ ofFinset (infoSet volume f (sc j)) S := fun S => by
    simp only [G, ofFinset]; split_ifs with h
    · refine ⟨le_ciInf fun w => hnn _ _, (ciInf_le (hbd _) ⟨Pi.single j 1, by simp⟩).trans (le_of_eq ?_)⟩
      simp only [h1]
    · simp
  have hGm : ∀ n, Measurable fun u : ℕ → Freq d => G (ptSet u n) := by
    refine measurable_ofFinset_ptSet _ fun n => ?_
    simp only [effN_eq_rat hfi hf0 hsm hB' j _ (hnn _)]
    exact Measurable.iInf fun r => measurable_infoSet_image (hw _) n
  have h := H f (sc j) hf0 hfe hfm hfi hr (hsm j) hsj P U hUm hind hid hUD hat
  refine ⟨fun n ω => ?_, h.2.2.2.2.2.2.2 G hGm hG⟩
  have hp : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨div_nonneg (hG _).1 hp, (div_le_div_of_nonneg_right (hG _).2 hp).trans (h.1 n ω).2.2⟩
end Random

/-! ## `prop:qumle`: `ass:nlbeta`(iv) as printed gives the input `hIV` -/
section Qumle
open MLEJets.NlBeta Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.R1 GaussianLean.L2Compression MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
variable {d q r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Q^{(K)}(θ)`, `Q_K` of `ass:nlglobal` in the coordinates centred at `K` (`δ_{τ^{(K)}} = δ_τ - 2δ_β log K`; the envelopes of `τ`, `β` have
`∫_{|ω|≤K}m² ≍ K^d`). -/
def QK (P : NlBetaFamily q r d) (γ : Fin q → ℝ) (K : ℝ) (θ : Fin q → ℝ) : ℝ :=
  (((θ P.iτ - P.ϑ0 P.iτ) - 2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log K) ^ 2 + (θ P.iβ - P.ϑ0 P.iβ) ^ 2) * K ^ d +
    ∑ b, if b = P.iτ ∨ b = P.iβ then 0 else (θ b - P.ϑ0 b) ^ 2 * bSqP d (γ b) K

/-- **`ass:nlbeta`(iv)**, as printed. -/
def AssNlbetaIV (P : NlBetaFamily q r d) (γ : Fin q → ℝ) (Θ : Set (Fin q → ℝ)) : Prop :=
  ∀ C₀ : ℝ, ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∀ θ ∈ Θ, |θ P.iβ - P.ϑ0 P.iβ| ≤ C₀ / Real.log K →
    c * QK P γ K θ - C₁ ≤ ∫ ω in closedBall (0 : E) K, (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2

theorem hIV_of_nlbetaIV (hd : 1 ≤ d) (P : NlBetaFamily q r d) (γ : Fin q → ℝ) {Θ : Set (Fin q → ℝ)} (h4 : AssNlbetaIV P γ Θ) (L : ℕ → ℝ)
    (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ}
    (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) {C0 : ℝ} (hC0 : 0 < C0) :
    ∃ c4 C4 : ℝ, 0 < c4 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ u ∈ P.calU L Δ Θ (cutP C0 L) n,
      c4 * P.QpT L Δ n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
        (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)), (P.p1CovC L Kd x Δ).rE n u P.η0 ω ^ 2) + C4 := by
  obtain ⟨c, hc, C₁, hC₁, K₀, H⟩ := h4 (2 * C0)
  refine ⟨c, C₁, hc, fun s hs hs2 => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : Tendsto (fun n => (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) atTop atTop := (tendsto_rpow_atTop (inv_pos.2 hd0)).comp hK
  have hT : Tendsto (fun n => s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) atTop atTop := hpow.const_mul_atTop hs
  have hlog : Tendsto (fun n => Real.log (Kd n) / d) atTop atTop := (Real.tendsto_log_atTop.comp hK).atTop_div_const hd0
  filter_upwards [hT.eventually_ge_atTop K₀, hT.eventually_gt_atTop 1, hK.eventually_gt_atTop 0, hlog.eventually_ge_atTop (2 * BL + 1)]
    with n h1 h2 h3 h4 u hu
  obtain ⟨hθ, hb⟩ := hu
  set K := s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) with hKdef
  have hlogK : Real.log K = Real.log s + Real.log (Kd n) / d := by
    rw [hKdef, Real.log_mul hs.ne' (by positivity), Real.log_rpow h3]; ring
  have hlK0 : 0 < Real.log K := Real.log_pos h2
  have hls : Real.log s ≤ 0 := Real.log_nonpos hs.le (by linarith)
  have hLn := abs_le.1 (hL n)
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL n)
  have hL1 : 1 ≤ L n := by linarith [hLn.1]
  have hle : Real.log K ≤ 2 * L n := by
    rw [hlogK]; linarith [hLn.1]
  have hbe : P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ = Δ n P.iβ * u P.iβ := by rw [P.cptN_beta]; ring
  have hcut : |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| ≤ 2 * C0 / Real.log K := by
    rw [hbe]
    refine hb.trans ?_
    unfold cutP
    rw [max_eq_left hL1, div_le_div_iff₀ (by linarith) hlK0]
    nlinarith
  have := H K h1 _ hθ hcut
  have eQ : P.QpT L Δ n u γ K = QK P γ K (P.cptN L Δ n u) := by
    unfold NlBetaFamily.QpT QK
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold NlBetaFamily.BvT NlBetaFamily.γT
    split_ifs
    · simp
    · rw [sq_abs]; rfl
  rw [eQ]
  have eR : ∀ ω : E, (P.p1CovC L Kd x Δ).rE n u P.η0 ω = Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / Real.exp (P.ℓ P.ϑ0 P.η0 ω) - 1 := fun ω => rfl
  simp only [eR]
  linarith
end Qumle

section QumleLocal
open MLEJets.NlBeta Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
variable {d q r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:nlbeta`(iv)** as printed, for the paper's local family. -/
def AssNlbetaIVL (L : NlBetaLocal q r d) (γ : Fin q → ℝ) (Θ : Set (Fin q → ℝ)) : Prop :=
  ∀ C₀ : ℝ, ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∀ θ ∈ Θ, |θ L.iβ - L.ϑ0 L.iβ| ≤ C₀ / Real.log K →
    c * ((((θ L.iτ - L.ϑ0 L.iτ) - 2 * (θ L.iβ - L.ϑ0 L.iβ) * Real.log K) ^ 2 + (θ L.iβ - L.ϑ0 L.iβ) ^ 2) * K ^ d +
      ∑ b, if b = L.iτ ∨ b = L.iβ then 0 else (θ b - L.ϑ0 b) ^ 2 * bSqP d (γ b) K) - C₁ ≤
    ∫ ω in closedBall (0 : E) K, (Real.exp (L.ℓ θ L.η0 ω) / Real.exp (L.ℓ L.ϑ0 L.η0 ω) - 1) ^ 2

set_option maxHeartbeats 1600000 in
/-- **`prop:qumle`** with `ass:nlbeta`(iv) as printed: `prop_qumle_local_51s` with its hypothesis `hIV` replaced. -/
theorem prop_qumle_IV (L : NlBetaLocal q r d) [MeasurableSpace (P2Vec r)] (P : NlBetaFamily q r d) {Θc : Set (Fin q → ℝ)}
    (h0 : L.ϑ0 ∈ Θc) {δ : ℝ} (hδ : 0 < δ) (hϑ : P.ϑ0 = L.ϑ0) (hη : P.η0 = L.η0) (hiτ : P.iτ = L.iτ)
    (hiβ : P.iβ = L.iβ)
    (hagree : ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
      P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω)
    (hd : 1 ≤ d) (Lc : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => L.ℓ L.ϑ0 L.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * GaussianLean.R1.wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (L.sc b))
    (hsenv : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, |L.sc b ω| ≤ Ce * GaussianLean.R1.wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, ‖fderiv ℝ (L.sc b) ω‖ ≤ Cg * GaussianLean.R1.wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (L.sc L.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), L.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * L.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ L.iτ → b ≠ L.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), L.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |Lc n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => GaussianLean.R1.wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball L.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHH' : H ⊆ L.H') (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    (hIV : AssNlbetaIVL L γ Θn)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (L.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (L.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.L
      (Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀) (fun n => {u | P.cptN Lc (P.ΔP Lc Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.Γ n
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.Z n
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx
          (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx)) (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
          (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet Lc (P.ΔP Lc Kd x hx) Θn H₁ (cutP C0 Lc) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
            (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  have hΘ : ∀ θ ∈ Θn, ∃ θ' ∈ Θc, ‖θ - θ'‖ < δ := fun θ hθ => ⟨θ, hmargin θ hθ (mem_ball_self hρ), by simpa using hδ⟩
  have h4 : AssNlbetaIV P γ Θn := fun C₀ => by
    obtain ⟨c, hc, C₁, hC₁, K₀, H⟩ := hIV C₀
    refine ⟨c, hc, C₁, hC₁, K₀, fun K hK θ hθ hb => ?_⟩
    have e1 : ∀ ω, P.ℓ θ P.η0 ω = L.ℓ θ L.η0 ω := fun ω => by rw [hη]; exact (hagree θ (hΘ θ hθ) _ L.η0_mem ω).1
    have e0 : ∀ ω, P.ℓ L.ϑ0 P.η0 ω = L.ℓ L.ϑ0 L.η0 ω := fun ω => by
      rw [hη]; exact (hagree L.ϑ0 ⟨L.ϑ0, h0, by simpa using hδ⟩ _ L.η0_mem ω).1
    simp only [QK, hϑ, e1, e0, hiτ, hiβ, hϑ]
    exact H K hK θ hθ (by rwa [hiβ, hϑ] at hb)
  obtain ⟨c4, C4, hc4, hIV'⟩ := hIV_of_nlbetaIV hd P γ h4 Lc Kd x (P.ΔP Lc Kd x hx) hK hL hC0
  exact NlBetaLocal.prop_qumle_local_51s L P h0 hδ hϑ hη hiτ hiβ hagree hd Lc Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHH' hH₁ hH₁c hH₁n hSB Wh O hD2c hF3 hc4 hIV' hFarB hMη hC0' hgradAll hη₁ hS
end QumleLocal

/-! ## `lem:pc-info`: the instances `F = f_h` and `g_h = f_h + σ²(h/2π)^d` -/
section PcInfo
open MLEJets MLEJets.Bridge Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The noisy folded density `g_h = f_h + σ²(h/2π)^d` (`σ² = 0`: `f_h`). -/
def gFold (f : (Fin d → ℝ) → ℝ) (σ2 h : ℝ) (ω : E) : ℝ := foldE h f ω + σ2 * (h / (2 * π)) ^ d

/-- `f_h` and `g_h` satisfy (i)-(iv) of `sec:taper` and the hypotheses of `lem:pc-facts`. -/
theorem gFold_facts {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s σ2 : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) (heven : ∀ η, f (-η) = f η) (hσ : 0 ≤ σ2) :
    (∃ CF Mx Cg, P3PcFactsHyp (gFold (d := d) f σ2) CF Mx Cg) ∧ (∃ β Cf c0 CI, GridHyp (gFold (d := d) f σ2) β Cf c0 CI) ∧
    (∀ h (ω : E), gFold f σ2 h (-ω) = gFold f σ2 h ω) ∧ (∀ h q (ω : E), gFold f σ2 h (ω + dualPt h q) = gFold f σ2 h ω) ∧
    ∀ h, 0 < h → h ≤ 1 → IntegrableOn (gFold (d := d) f σ2 h) (Ch h) := by
  have hs0 : 0 < s := (Nat.cast_nonneg d).trans_lt hs
  have G := gridHyp_foldE (d := d) hc hlo hhi hs hmeas
  have F := p3PcFactsHyp_foldE (d := d) hc hlo hhi hs hA hmeas hf hf'
  have ha : ∀ h : ℝ, 0 < h → 0 ≤ σ2 * (h / (2 * π)) ^ d := fun h hh => by have := pi_pos; positivity
  have hvol : ∀ h : ℝ, 0 < h → σ2 * (h / (2 * π)) ^ d * volume.real (Ch h : Set E) ≤ σ2 := fun h hh => by
    have := pi_pos
    rw [MLEJets.Bridge.vol_ccell_56d hh, mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm h, div_self (by positivity), one_pow, mul_one]
  have hCF1 : 1 ≤ foldOneConst C s d / c := (G.ratio 1 one_pos le_rfl).one_le_Cf
  have cls : ∀ h, 0 < h → h ≤ 1 → MLEJets.TV57b.GridCls_58b (s / 2) (foldOneConst C s d / c) (c * (1 + π) ^ (-s)) (foldOneConst C s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) (max 1 √d * A) h (foldE (d := d) h f) := fun h hh hh1 =>
    ⟨G.ratio h hh hh1, G.lower h hh hh1, G.intC h hh hh1, F.grad.diff h hh, F.grad.grad h hh⟩
  have cls' := fun h hh hh1 => RvC.cls_add (σ2 := σ2) (cls h hh hh1) (ha h hh) (hvol h hh)
  refine ⟨⟨foldOneConst C s d / c, s, max 1 √d * A, F.CF_nonneg, fun h hh ω => add_pos_of_pos_of_nonneg (F.pos h hh ω) (ha h hh), fun h => (F.meas h).add_const _,
      fun h hh hh1 ω ζ => ?_, ⟨fun h hh => (F.grad.diff h hh).add_const _, fun h hh ω => ?_⟩⟩,
    ⟨s / 2, foldOneConst C s d / c, c * (1 + π) ^ (-s), (foldOneConst C s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) + σ2, G.beta_nonneg, fun h hh hh1 => (cls' h hh hh1).ratio, G.c0_pos,
      fun h hh hh1 => (cls' h hh hh1).lower, fun h hh hh1 => (cls' h hh hh1).intC⟩,
    fun h ω => ?_, fun h p ω => ?_, fun h hh hh1 => ?_⟩
  · have := (cls' h hh hh1).ratio.ratio ω (ω - ζ)
    rw [sub_sub_cancel, show 2 * (s / 2) = s by ring] at this; exact this
  · refine le_trans ?_ (F.grad.grad h hh ω)
    have hp := F.pos h hh ω
    have hD := (F.grad.diff h hh ω).hasFDerivAt
    show ‖fderiv ℝ (fun x => Real.log (foldE h f x + _)) ω‖ ≤ _
    rw [(hD.log hp.ne').fderiv, ((hD.add_const _).log (by linarith [ha h hh])).fderiv, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h0 := ha h hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact inv_anti₀ hp (by linarith)
  · unfold gFold; rw [foldE_neg_of_even heven]
  · unfold gFold; rw [foldE_add_dual]
  · exact integrableOn_F (cls' h hh hh1).ratio h

/-- **`lem:pc-info` for `F = f_h` (`σ² = 0`) and for the noisy folded density `F = g_h = f_h + σ²(h/2π)^d`** of a single spectral density `f` with
`c(1+|ω|)^{-2b} ≤ f ≤ C(1+|ω|)^{-2b}`, `2b = s₀ > d`, `|∇log f| ≤ A₀w₁`: `P3_thm_info_folded_env` with every hypothesis on `F` proved. -/
theorem pc_info_gFold (Cv : P3FoldCov q r d) (Aₜ : P3Atoms q r Cv.toCovData.N)
    {S : ℕ → Fin q → (Fin d → ℝ) → ℝ}
    {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A₀ c₀ C₀ s₀ σ2 : ℝ} (hc : 0 < c₀)
    (hlo : ∀ η, c₀ * (1 + ‖η‖) ^ (-s₀) ≤ f η) (hhi : ∀ η, f η ≤ C₀ * (1 + ‖η‖) ^ (-s₀)) (hs₀ : (d : ℝ) < s₀) (hA₀ : 0 ≤ A₀) (hmeas : Measurable f)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A₀ * wEnv 1 η * f η) (heven : ∀ η, f (-η) = f η) (hσ : 0 ≤ σ2)
    (hh : ∀ n, 0 < Cv.h n) (hh1 : ∀ n, Cv.h n ≤ 1) (htend : Tendsto Cv.h atTop (𝓝 0))
    (hF0 : ∀ n, Cv.F n 0 Cv.η0 = gFold f σ2 (Cv.h n))
    (hdF : ∀ n a, ∀ ω ∈ (Ch (Cv.h n) : Set E),
      Cv.dF n Cv.η0 a ω = S n a (WithLp.ofLp ω) * gFold f σ2 (Cv.h n) ω)
    (hx : ∀ n, Function.Injective (Cv.x n))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hxg : ∀ n j, Cv.x n j ∈ Dd ∧ ∃ k : Fin d → ℤ, Cv.x n j = latticePt d (Cv.h n) k)
    (hcov : ∀ n (k : Fin d → ℤ), latticePt d (Cv.h n) k ∈ Dd → ∃ j, Cv.x n j = latticePt d (Cv.h n) k)
    (hsm : ∀ n a, Measurable (S n a))
    (hse : ∀ n a ω, S n a (-ω) = S n a ω)
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    (hMb : ∀ n, ∃ B, ∀ a ω, Me n a ω ≤ B)
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |S n a ω| ≤ K * Me n a ω)
    (s' : ℕ → Fin q → E → E →L[ℝ] ℝ)
    (hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (fun ω : E => S n a (WithLp.ofLp ω)) (s' n a y)
        {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (Cv.h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n a y‖ ≤ K * Me n a (WithLp.ofLp y) * mEnv (Cv.h n) 1 (WithLp.ofLp y))
    {A : ℝ} (hA0 : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) Cv.h (fun n => Me n a) (fun n => Cv.Δ n a) A)
    (hΔ : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (Cv.h n) 0, S n a ω * S n a ω ∧
      Cv.Δ n a = ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (Cv.h n) 0, S n a ω * S n a ω) ^ (-(1 : ℝ) / 2)) :
    Tendsto (fun n => P3norm ((Cv.toCovData.toModel Aₜ).Δ n)
      ((Cv.toCovData.toModel Aₜ).Info n 0 (Cv.toCovData.toModel Aₜ).η0 -
        p3JmatS Cv.h S ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) := by
  obtain ⟨⟨CF, Mx, Cg, hF⟩, ⟨β, Cf, c0, CI, hG⟩, he, hp, hi⟩ := gFold_facts (d := d) hc hlo hhi hs₀ hA₀ hmeas hf hf' heven hσ
  exact P3_thm_info_folded_env Cv Aₜ (gFold f σ2) hF hG he (fun n q ω => hp _ q ω) hh hh1 htend hF0 hdF hx hDm hDd hDd0 hDf hxg hcov
    (fun n => hi _ (hh n) (hh1 n)) hsm hse hMe0 hMec hMb hK hsb s' hsd hsdb hA0 henv hΔ
end PcInfo

/-! ## `gd-thm:bound`: the constants -/
section Bound
open MLEJets.Partials19c MeasureTheory Metric Module GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real
variable {d : ℕ} [Nontrivial (Freq d)]
/-- **`gd-thm:bound`(b)-(c) with the constants of the paper**: `C` and `ρ(ε)` depend only on `f` and `D` (they come before the direction `v`, i.e. before
`s = s_v`) and the same `C`, `ρ(ε)` serve in (b) and (c). -/
theorem gd_thm_bound_const {D : Set (Freq d)} {f : Freq d → ℝ} {CF M : ℝ} (hb : Bornology.IsBounded D) (hv : 0 < (volume (closure D)).toReal)
    (hCF : 0 ≤ CF) (hpos : ∀ x, 0 < f x) (heven : ∀ ω, f (-ω) = f ω) (hfm : Measurable f) (hratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ)) (hfi : Integrable f) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → ∀ ω, gramDens volume x f ω ≤ C) ∧
      ∀ ε > 0, ∃ ρ : ℝ,
        (∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → ∀ ω, ρ ≤ ‖ω‖ → gramDens volume x f ω ≤ cEps D ε) ∧
        ∀ s : Freq d → ℝ, Measurable s → (Integrable fun ω => s ω * f ω) → (Integrable fun ω => s ω ^ 2 * f ω) →
          ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
          ENNReal.ofReal (designInfo x f s) ≤ 2⁻¹ * (ENNReal.ofReal C * (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (s ω ^ 2)) +
            ENNReal.ofReal (cEps D ε) * bathtubSup volume {ω : Freq d | ρ ≤ ‖ω‖} (fun ω => ENNReal.ofReal (s ω ^ 2))
              (ENNReal.ofReal (n / cEps D 0))) := by
  have R : ∀ s : Freq d → ℝ, Measurable s → (Integrable fun ω => s ω * f ω) → (Integrable fun ω => s ω ^ 2 * f ω) → RatesHyp D f s CF M :=
    fun s h1 h2 h3 => (RatesPaper.toRatesHyp ⟨hb, hv, hCF, hpos, heven, hfm, h1, hratio, hslow, hfi, h2, h3⟩)
  have R0 := R (fun _ => 0) measurable_const (by simp) (by simp)
  obtain ⟨C, hC, h1⟩ := christDens_le hb CF M hCF
  have hk : ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → ∀ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal C :=
    fun x hx hxD ω => (R0.christ x hx hxD ω).trans (h1 f hpos hfm hratio _ (R0.design x hx hxD).1 ω)
  refine ⟨C, hC, fun x hx hxD ω => (ENNReal.ofReal_le_ofReal_iff hC).1 (hk x hx hxD ω), fun ε hε => ?_⟩
  obtain ⟨ρ, hρ⟩ := christDens_le_far hb hv CF M hCF f hpos hfm hratio hslow ε hε
  have hce := cEps_pos hv hε.le
  have hk2 : ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → ∀ ω, ρ ≤ ‖ω‖ →
      ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal (cEps D ε) :=
    fun x hx hxD ω hω => (R0.christ x hx hxD ω).trans (hρ _ (R0.design x hx hxD).1 ω hω)
  refine ⟨ρ, fun x hx hxD ω hω => (ENNReal.ofReal_le_ofReal_iff hce.le).1 (hk2 x hx hxD ω hω), fun s h1 h2 h3 n x hx hxD => ?_⟩
  obtain ⟨-, hkm, hmass, hI⟩ := (R s h1 h2 h3).design x hx hxD
  refine hI.trans ?_
  gcongr
  refine GaussianLean.gdhs_c volume _ _ hkm (ENNReal.measurable_ofReal.comp (h1.pow_const 2)) _ _ (ENNReal.ofReal n) _
    (ENNReal.ofReal_pos.2 hce).ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hk x hx hxD) (hk2 x hx hxD) hmass ?_
  rw [← ENNReal.ofReal_div_of_pos hce]
  have h0 := cEps_pos hv (le_refl (0 : ℝ))
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 ?_)
  unfold cEps
  gcongr
end Bound
end RvKB
end PartB

section PartC
namespace RvKB
open MLEJets MLEJets.PcLower
open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Matrix
open GaussianLean.Poisson
open scoped Real ComplexConjugate ComplexOrder
set_option autoImplicit false
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem pc_lower_c {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) {Ce4 : Fin q → ℝ}
    (hCe4 : ∀ a δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (hs n) 0 \ gridCube (hs n) δ,
      Δ a n * Me a n ω ≤ Ce4 a * hs n ^ ((d : ℝ) / 2)) :
    ∃ Cδ, Cδ = C2 ^ 2 * (q * (∑ a, |Ce4 a|) ^ 2 * (2 * π) ^ d * d) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ rL : ℝ, 0 ≤ rL → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R CR Cr η : ℝ), 0 ≤ R → 0 ≤ CR → 0 ≤ Cr → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ {K : Type} [Fintype K] (σ : K → ℝ) (c T : ℝ), 0 ≤ c →
        ∀ (Q : K → Set E) (pt : K → E) (ν ρ : ℝ) (N : Set E),
        (∀ k, MeasurableSet (Q k)) → Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) Q →
        (∀ k, Q k ⊆ Ch (hs n)) → 0 < ν → (∀ k, volume.real (Q k) = ν) → (∀ k, volume (Q k) < ⊤) →
        (∀ k, pt k ∈ Chd (hs n) δ) → (∀ k, ∀ ω ∈ Q k, ‖ω - pt k‖ ≤ rL) →
        MeasurableSet N → N ⊆ Ch (hs n) → (Chd (hs n) δ \ Metric.ball (0 : E) ρ) ⊆ (⋃ k, Q k) ∪ N →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (Sinf Eρ CN : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ R → |s (pt k + ξ) - s (pt k)| ≤
            CR * (envBar (fun a => Me a n) (fun a => Δ a n) v (pt k) * mEnv (hs n) 1 (WithLp.ofLp (pt k)))) →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ rL → |s (pt k + ξ) - s (pt k)| ≤
            Cr * (envBar (fun a => Me a n) (fun a => Δ a n) v (pt k) * mEnv (hs n) 1 (WithLp.ofLp (pt k)))) →
          (∀ k, σ k = sQ (F (hs n)) s (hs n) χ (pt k) / Nk (F (hs n)) (hs n) χ (pt k)) →
          0 ≤ CN → ∫ ω in N, envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2 ≤ Eρ + CN * (∑ a, v a ^ 2) * hs n →
          0 ≤ Eρ → ∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ →
          GaussianLean.R1.TraceLowerBound c ν η T σ →
          c *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + C2 ^ 2 * CN * hs n + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * Eρ - η⁻¹ * (3 * (ν * Fintype.card K * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ T := by
  have hp := Real.pi_pos
  -- constants of the envelope system
  choose Ce1 hCe1 using fun a => (henv a).e1
  choose Ce2 hCe2 using fun a => (henv a).e2
  set Cs := 1 + ∑ a, |Ce1 a| with hCs_def
  have hCs1 : 1 ≤ Cs := by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (Ce1 a); linarith
  have hCe1le : ∀ a, Ce1 a ≤ Cs := fun a => by
    have := Finset.single_le_sum (f := fun b => |Ce1 b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self (Ce1 a)
    exact h2.trans (by rw [hCs_def]; linarith)
  set Ce2s := ∑ a, |Ce2 a|
  have hCe2s : 0 ≤ Ce2s := Finset.sum_nonneg fun a _ => abs_nonneg _
  set Ce4s := ∑ a, |Ce4 a|
  have hCe4s : 0 ≤ Ce4s := Finset.sum_nonneg fun a _ => abs_nonneg _
  set Cδ := C2 ^ 2 * (q * Ce4s ^ 2 * (2 * π) ^ d * d)
  refine ⟨Cδ, rfl, fun δ hδ hδ2 rL hrL => ?_⟩
  set Cs' := Cs * (1 + rL) ^ A * (1 + rL)
  have hrA : 1 ≤ (1 + rL) ^ A := Real.one_le_rpow (by linarith) hA
  have hCsA : 1 ≤ Cs * (1 + rL) ^ A := by nlinarith
  have hCsle : Cs * (1 + rL) ^ A ≤ Cs' := le_mul_of_one_le_right (by linarith) (by linarith)
  have hCs' : 1 ≤ Cs' := hCsA.trans hCsle
  obtain ⟨C, hC, hgrid⟩ := pc_lower_grid hF hχ hne hδ (by linarith) hA hCs'
  set Cτ := 3 * C ^ 2 * Cs' ^ 2 * C2 ^ 2 * q * Ce2s
  refine ⟨Cτ, by positivity, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, h0, hh0, hgrid'⟩ := hgrid Mx hMx
  refine ⟨CM, hCM, fun R CR Cr η hR hCR hCr hη hη1 => ?_⟩
  -- the sequence `ε'_h = ∑_a Δ_{aa}² ∫_{C_h} (M^h_a)² m_1²` and `ε_h`
  set ε' : ℕ → ℝ := fun n => ∑ a, Δ a n ^ 2 * ∫ x in gridCube (hs n) 0, Me a n x ^ 2 * mEnv (hs n) 1 x ^ 2
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => (henv a).e3a
    simpa using this
  set K1 := (1 + Cs') * Cr * Cs' ^ 2
  refine ⟨fun n => K1 * q * C2 * Real.sqrt (ε' n * Ce2s) + η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q * ε' n, ?_, ?_⟩
  · have h1 : Tendsto (fun n => Real.sqrt (ε' n * Ce2s)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => ε' n * Ce2s) atTop (𝓝 0) := by simpa using hε'.mul_const Ce2s
      have := ((Real.continuous_sqrt.tendsto 0).comp h0)
      rw [Real.sqrt_zero] at this; exact this
    have := (h1.const_mul (K1 * q * C2)).add (hε'.const_mul (η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q))
    simpa [mul_assoc] using this
  filter_upwards [hlim (Iic_mem_nhds hh0)] with n hn
  intro K _ σ c T hc0 Q pt ν ρ N hm hdisj hsub hν0 hν hfin hpt hrL' hN hNsub
    hcov v s Sinf Eρ CN hs_meas hsm hsinf hoscR hoscr hσ hCN hNint hEρ hρint hT
  set h := hs n
  have hh := hpos n
  set eb := envBar (fun a => Me a n) (fun a => Δ a n) v
  set m1 : E → ℝ := fun ω => mEnv h 1 (WithLp.ofLp ω)
  set V := ∑ a, v a ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun a _ => sq_nonneg _
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun a => hM0 a n) (fun a => hΔ0 a n) v
  have hebc : Continuous eb := continuous_envBar (fun a => hMc a n) _ v
  have hm1c : Continuous m1 := (continuous_mEnv h 1).comp (PiLp.continuous_ofLp 2 _)
  have hm10 : ∀ ω, 0 ≤ m1 ω := fun ω => mEnv_nonneg _ _ _
  have hgrow : ∀ ω ξ, eb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * eb ω :=
    envBar_growth hA (fun a => hΔ0 a n) (fun a x y => (hCe1 a n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCe1le a) (by positivity)) (hM0 a n x))) (fun a => hM0 a n) (by linarith) v
  have hgrowL0 : ∀ k, ∀ ω ∈ Q k, eb ω ≤ Cs * (1 + rL) ^ A * eb (pt k) ∧
      eb (pt k) ≤ Cs * (1 + rL) ^ A * eb ω := by
    intro k ω hω
    have hr := hrL' k ω hω
    have hpow : (1 + ‖ω - pt k‖) ^ A ≤ (1 + rL) ^ A := Real.rpow_le_rpow (by positivity) (by linarith) hA
    constructor
    · have := hgrow (pt k) (ω - pt k)
      rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (heb0 _))
    · have := hgrow ω (pt k - ω)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (heb0 _))
  have hgrowL : ∀ k, ∀ ω ∈ Q k, eb ω ≤ Cs' * eb (pt k) ∧ eb (pt k) ≤ Cs' * eb ω := fun k ω hω =>
    ⟨(hgrowL0 k ω hω).1.trans (mul_le_mul_of_nonneg_right hCsle (heb0 _)),
      (hgrowL0 k ω hω).2.trans (mul_le_mul_of_nonneg_right hCsle (heb0 _))⟩
  -- `ō(k) ≤ C_*(1+r_L)^{A+1}ō(ω)` on the cells, from (e1) and `m₁(k) ≤ (1+r_L)m₁(ω)`
  have hobc : ∀ k, ∀ ω ∈ Q k, eb (pt k) * m1 (pt k) ≤ Cs' * (eb ω * m1 ω) := by
    intro k ω hω
    have hr := hrL' k ω hω
    have hm1s : m1 (pt k) ≤ (1 + rL) * m1 ω := by
      have := (mEnv_shift (h := h) zero_le_one (WithLp.ofLp ω) (WithLp.ofLp (pt k - ω))).2
      rw [← WithLp.ofLp_add, add_sub_cancel, Real.rpow_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (hm10 ω))
      have := norm_ofLp_le (pt k - ω)
      rw [norm_sub_rev] at hr
      linarith
    calc eb (pt k) * m1 (pt k) ≤ (Cs * (1 + rL) ^ A * eb ω) * ((1 + rL) * m1 ω) :=
          mul_le_mul (hgrowL0 k ω hω).2 hm1s (hm10 _) (mul_nonneg (by linarith) (heb0 ω))
      _ = Cs' * (eb ω * m1 ω) := by simp only [Cs']; ring
  have hcpt := isCompact_Ch (d := d) h
  have hobi : IntegrableOn (fun ω => (eb ω * m1 ω) ^ 2) (Ch h) :=
    ((hebc.mul hm1c).pow 2).continuousOn.integrableOn_compact hcpt
  have hmbi : IntegrableOn (fun ω => (C2 * eb ω) ^ 2) (Ch h) :=
    ((continuous_const.mul hebc).pow 2).continuousOn.integrableOn_compact hcpt
  have hg := hgrid' h hh hn σ c T hc0 Q pt ν rL
    (Chd h δ \ Metric.ball (0 : E) ρ) N hm hdisj hsub hν0 hν hfin hpt hrL' hN hcov s (fun ω => C2 * eb ω)
    (fun ω => eb ω * m1 ω) Sinf R CR Cr Cs' η hs_meas hsm
    (fun ω ξ => by
      have := hgrow ω ξ
      have h2 : Cs * (1 + ‖ξ‖) ^ A ≤ Cs' * (1 + ‖ξ‖) ^ A :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc C2 * eb (ω + ξ) ≤ C2 * (Cs * (1 + ‖ξ‖) ^ A * eb ω) := mul_le_mul_of_nonneg_left this hC2
        _ ≤ C2 * (Cs' * (1 + ‖ξ‖) ^ A * eb ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (heb0 ω)) hC2
        _ = _ := by ring)
    hsinf hR hCR hCr (by linarith) (fun ω => mul_nonneg (heb0 ω) (hm10 ω)) hobi hmbi (hmbi.mono_set hNsub)
    hoscR hoscr
    (fun k ω hω => by
      calc C2 * eb ω ≤ C2 * (Cs' * eb (pt k)) := mul_le_mul_of_nonneg_left (hgrowL k ω hω).1 hC2
        _ = _ := by ring)
    hobc
    (fun k ω hω => by
      calc C2 * eb (pt k) ≤ C2 * (Cs' * eb ω) := mul_le_mul_of_nonneg_left (hgrowL k ω hω).2 hC2
        _ = _ := by ring)
    hσ hη hη1 hT
  -- the integrals
  set I := ∫ ω in Ch h, s ω ^ 2
  set IA := ∫ ω in Chd h δ \ Metric.ball (0 : E) ρ, s ω ^ 2
  set Io := ∫ ω in Ch h, (eb ω * m1 ω) ^ 2
  set Im := ∫ ω in Ch h, (C2 * eb ω) ^ 2
  set IN := ∫ ω in N, (C2 * eb ω) ^ 2
  have hpre := Ch_eq_preimage (d := d) hh
  -- `∫ ō² ≤ q|v|²ε'_h`
  have hIo : Io ≤ q * V * ε' n := by
    have := int_envBar_sq_le (d := d) (Me := fun a => Me a n) (Δ := fun a => Δ a n)
      (w := fun x => mEnv h 1 x ^ 2) (S := gridCube h 0) (fun x => sq_nonneg _)
      (fun a => integrableOn_gridCube (((hMc a n).pow 2).mul ((continuous_mEnv h 1).pow 2)) h 0) v
    rw [← hpre] at this
    refine le_trans (le_of_eq ?_) this
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [m1]; ring)
  -- `∫ m̄² ≤ C₂²q|v|²C_{e2}`
  have hIm : Im ≤ C2 ^ 2 * (q * V * Ce2s) := by
    have := int_envBar_sq_le (d := d) (Me := fun a => Me a n) (Δ := fun a => Δ a n)
      (w := fun _ => 1) (S := gridCube h 0) (fun x => zero_le_one)
      (fun a => integrableOn_gridCube (((hMc a n).pow 2).mul continuous_const) h 0) v
    rw [← hpre] at this
    simp only [mul_one] at this
    have h2 : ∑ a, Δ a n ^ 2 * ∫ x in gridCube h 0, Me a n x ^ 2 ≤ Ce2s :=
      Finset.sum_le_sum fun a _ => (hCe2 a n).trans (le_abs_self _)
    have h3 : Im = C2 ^ 2 * ∫ ω in Ch h, eb ω ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [h3]
    refine mul_le_mul_of_nonneg_left (this.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hIo0 : 0 ≤ Io := integral_nonneg fun ω => sq_nonneg _
  have hIm0 : 0 ≤ Im := integral_nonneg fun ω => sq_nonneg _
  -- `√Io √Im ≤ q|v|²C₂√(ε'C_{e2})`
  have hsq : Real.sqrt Io * Real.sqrt Im ≤ q * V * C2 * Real.sqrt (ε' n * Ce2s) := by
    rw [← Real.sqrt_mul hIo0]
    have hε0 : 0 ≤ ε' n := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _)
      (setIntegral_nonneg (gridCube_measurable _ _) fun x _ => by positivity)
    have : Io * Im ≤ (q * V * C2) ^ 2 * (ε' n * Ce2s) := by
      calc Io * Im ≤ (q * V * ε' n) * (C2 ^ 2 * (q * V * Ce2s)) := mul_le_mul hIo hIm hIm0 (by positivity)
        _ = _ := by ring
    calc Real.sqrt (Io * Im) ≤ Real.sqrt ((q * V * C2) ^ 2 * (ε' n * Ce2s)) := Real.sqrt_le_sqrt this
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- `∫_N m̄² ≤ C₂²(E_ρ + C_N|v|²h)`
  have hIN : IN ≤ C2 ^ 2 * (Eρ + CN * V * h) := by
    have : IN = C2 ^ 2 * ∫ ω in N, eb ω ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [this]; exact mul_le_mul_of_nonneg_left hNint (sq_nonneg _)
  -- `∫_{C_h^δ \ B(0,ρ)} s² ≥ ∫_{C_h} s² - Cδ|v|² - E_ρ` by (e4)
  have hs2i : IntegrableOn (fun ω => s ω ^ 2) (Ch h) := by
    refine (integrableOn_const (C := Sinf ^ 2) hcpt.measure_lt_top.ne).mono'
      (hs_meas.pow_const 2).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsinf ω) 2
  have hChd_m : MeasurableSet (Chd h δ : Set E) := by
    rw [Chd_eq_preimage hh]; exact (gridCube_measurable _ _).preimage (WithLp.measurable_ofLp _ _)
  have hball_m : MeasurableSet (Metric.ball (0 : E) ρ) := Metric.isOpen_ball.measurableSet
  have hChdsub : (Chd h δ : Set E) ⊆ Ch h := Chd_subset_Ch hh hδ.le
  have hsplit1 := integral_inter_add_sdiff hChd_m hs2i
  rw [Set.inter_eq_right.2 hChdsub] at hsplit1
  have hsplit2 := integral_inter_add_sdiff hball_m (hs2i.mono_set hChdsub)
  have hball : ∫ ω in Chd h δ ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ :=
    (setIntegral_mono_set (hs2i.mono_set Set.inter_subset_left)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.inter_subset_inter_left _ hChdsub))).trans hρint
  have hout : ∫ ω in Ch h \ Chd h δ, s ω ^ 2 ≤ Cδ * δ * V := by
    have hm : MeasurableSet ((Ch h : Set E) \ Chd h δ) := (measurableSet_Ch h).diff hChd_m
    have hbd : ∀ ω ∈ (Ch h : Set E) \ Chd h δ, s ω ^ 2 ≤ C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) := by
      intro ω hω
      have hω' : WithLp.ofLp ω ∈ gridCube (d := d) h 0 \ gridCube h δ := by
        rw [Ch_eq_preimage hh, Chd_eq_preimage hh] at hω; exact hω
      have heb : eb ω ≤ (∑ a, |v a|) * (Ce4s * h ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hCe4 a δ hδ hδ2 n _ hω').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |Ce4 b|) (fun b _ => abs_nonneg _)
          (Finset.mem_univ a))
      have hcs : (∑ a, |v a|) ^ 2 ≤ q * V := by
        have := sq_sum_abs_mul_le v (fun _ => (1 : ℝ)); simpa using this
      have hhd : (h ^ ((d : ℝ) / 2)) ^ 2 = h ^ d := by
        rw [← Real.rpow_natCast (h ^ ((d : ℝ) / 2)), ← Real.rpow_mul hh.le,
          show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast]
      have hs2 : s ω ^ 2 ≤ (C2 * eb ω) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsm ω) 2
      calc s ω ^ 2 ≤ (C2 * eb ω) ^ 2 := hs2
        _ ≤ (C2 * ((∑ a, |v a|) * (Ce4s * h ^ ((d : ℝ) / 2)))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC2 (heb0 ω)) (mul_le_mul_of_nonneg_left heb hC2) 2
        _ = C2 ^ 2 * ((∑ a, |v a|) ^ 2 * Ce4s ^ 2 * (h ^ ((d : ℝ) / 2)) ^ 2) := by ring
        _ ≤ C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) := by
          rw [hhd]; gcongr
    have hfin' : volume ((Ch h : Set E) \ Chd h δ) ≠ ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt hcpt.measure_lt_top |>.ne
    calc ∫ ω in Ch h \ Chd h δ, s ω ^ 2 ≤ ∫ ω in Ch h \ Chd h δ, C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) :=
          setIntegral_mono_on (hs2i.mono_set Set.sdiff_subset) (integrableOn_const hfin') hm hbd
      _ = volume.real ((Ch h : Set E) \ Chd h δ) * (C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * π / h) ^ d * (d * δ) * (C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d)) :=
          mul_le_mul_of_nonneg_right (volume_Ch_diff_le hh hδ.le (by linarith)) (by positivity)
      _ = Cδ * δ * V := by
          simp only [Cδ]
          have hhd0 : h ^ d ≠ 0 := by positivity
          rw [div_pow]; field_simp
  have hIA : I - Cδ * δ * V - Eρ ≤ IA := by
    have : I = (∫ ω in Chd h δ ∩ Metric.ball (0 : E) ρ, s ω ^ 2) + IA + ∫ ω in Ch h \ Chd h δ, s ω ^ 2 := by
      linarith
    linarith
  -- assembly
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) hg
  set τ := tauT χ (A + 2 * β) R
  set Y := Cδ * δ * V + Eρ + K1 * (q * V * C2 * Real.sqrt (ε' n * Ce2s)) + C2 ^ 2 * (Eρ + CN * V * h)
  have hY : 0 ≤ Y := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  have hX : IA - (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im - IN ≥ I - Y := by
    have := mul_le_mul_of_nonneg_left hsq hK1
    have e1 : (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im = K1 * (Real.sqrt Io * Real.sqrt Im) := by
      simp only [K1]; ring
    rw [e1]; simp only [Y]; linarith
  have h1 : (1 - η) * (IA - (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im - IN) ≥ (1 - η) * I - Y := by
    have h1a := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 1 - η)
    have h1b : (1 - η) * Y ≤ Y := mul_le_of_le_one_left hY (by linarith)
    rw [mul_sub] at h1a; linarith
  have h2 : 3 * (CR ^ 2 * Cs' ^ 2 * Io + (C * τ) ^ 2 * Cs' ^ 2 * Im +
      ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2) ≤
      3 * (CR ^ 2 * Cs' ^ 2 * (q * V * ε' n) + (C * τ) ^ 2 * Cs' ^ 2 * (C2 ^ 2 * (q * V * Ce2s)) +
      ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hIo (by positivity : 0 ≤ CR ^ 2 * Cs' ^ 2)
    have := mul_le_mul_of_nonneg_left hIm (by positivity : 0 ≤ (C * τ) ^ 2 * Cs' ^ 2)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hη.le)
  have e : (1 - η) * (∫ ω in Ch h, s ω ^ 2) - (Cδ * δ + Cτ * η⁻¹ * τ ^ 2 + C2 ^ 2 * CN * h +
      (K1 * q * C2 * Real.sqrt (ε' n * Ce2s) + η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q * ε' n)) * V -
      (1 + C2 ^ 2) * Eρ - η⁻¹ * (3 * (ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2)) =
      ((1 - η) * I - Y) - η⁻¹ * (3 * (CR ^ 2 * Cs' ^ 2 * (q * V * ε' n) +
        (C * τ) ^ 2 * Cs' ^ 2 * (C2 ^ 2 * (q * V * Ce2s)) + ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2)) := by
    simp only [Y, Cτ]; ring
  rw [e]
  linarith


theorem pc_lower_cells_c {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) {Ce4 : Fin q → ℝ}
    (hCe4 : ∀ a δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (hs n) 0 \ gridCube (hs n) δ,
      Δ a n * Me a n ω ≤ Ce4 a * hs n ^ ((d : ℝ) / 2)) :
    ∃ Cδ, Cδ = C2 ^ 2 * (q * (∑ a, |Ce4 a|) ^ 2 * (2 * π) ^ d * d) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ a : ℝ, 0 < a → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R CR Cr η : ℝ), 0 ≤ R → 0 ≤ CR → 0 ≤ Cr → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ)
        (σ : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)) → ℝ) (κ Tr : ℝ), 0 ≤ κ →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E, ‖ξ‖ ≤ R →
            |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
            CR * (envBar (fun a => Me a n) (fun a => Δ a n) v (lcPt d a k.1) *
              mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1)))) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E, ‖ξ‖ ≤ √d * a →
            |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
            Cr * (envBar (fun a => Me a n) (fun a => Δ a n) v (lcPt d a k.1) *
              mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1)))) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)),
            σ k = sQ (F (hs n)) s (hs n) χ (lcPt d a k.1) / Nk (F (hs n)) (hs n) χ (lcPt d a k.1)) →
          GaussianLean.R1.TraceLowerBound κ (a ^ d) η Tr σ →
          κ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * a),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * (a ^ d * (boxIdx d a ρ ((1 - δ) * π / hs n)).card * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ Tr := by
  have hp := Real.pi_pos
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower_c hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2 hCe4
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 a ha => ?_⟩
  have hsq := Real.sqrt_nonneg (d : ℝ)
  set rL := √d * a with hrL_def
  have hrL0 : 0 ≤ rL := by positivity
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ (by linarith) rL hrL0
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R CR Cr η hR hCR hCr hη hη1 => ?_⟩
  obtain ⟨ε, hε, H4⟩ := H3 R CR Cr η hR hCR hCr hη hη1
  -- the (e4) constants and `C_N`
  set Ce4s := ∑ b, |Ce4 b|
  have hCe4s : 0 ≤ Ce4s := Finset.sum_nonneg fun b _ => abs_nonneg _
  set CN := q * Ce4s ^ 2 * (d * a * (2 * π) ^ (d - 1))
  have hCN : 0 ≤ CN := by positivity
  refine ⟨fun n => C2 ^ 2 * CN * hs n + ε n, ?_, ?_⟩
  · simpa using (hlim.const_mul (C2 ^ 2 * CN)).add hε
  have hpos' : 0 < 2 * δ * π / a := by positivity
  filter_upwards [H4, hlim (Iic_mem_nhds hpos')] with n H5 hn
  set h := hs n
  have hh := hpos n
  set T := (1 - δ) * π / h with hT_def
  have hha : a / 2 ≤ δ * π / h := by
    have h1 : h ≤ 2 * δ * π / a := hn
    rw [le_div_iff₀ ha] at h1
    rw [le_div_iff₀ hh]; linarith
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hTh : T + a / 2 ≤ π / h := by
    have e : π / h = T + δ * π / h := by simp only [T]; field_simp; ring
    linarith
  intro ρ σ κ Tr hκ0 v s Sinf hs_meas hsm hsinf hoscR hoscr hσ hTr
  set eb := envBar (fun b => Me b n) (fun b => Δ b n) v
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun b => hM0 b n) (fun b => hΔ0 b n) v
  have hebc : Continuous eb := continuous_envBar (fun b => hMc b n) _ v
  set V := ∑ b, v b ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hcpt := isCompact_Ch (d := d) h
  have hChs : (Ch h : Set E) = sbox d (π / h) := rfl
  have hChds : (Chd h δ : Set E) = sbox d T := rfl
  -- the remainder set
  set N1 : Set E := Ch h ∩ Metric.ball (0 : E) (ρ + rL)
  set N2 : Set E := sbox d T \ sbox d (T - a / 2)
  set N := N1 ∪ N2
  have hN1m : MeasurableSet N1 := (measurableSet_Ch h).inter Metric.isOpen_ball.measurableSet
  have hN2m : MeasurableSet N2 := (sbox_measurableSet _).diff (sbox_measurableSet _)
  have hN2Ch : N2 ⊆ Ch h := fun ω hω => by
    rw [hChs]; exact sbox_mono (by linarith) hω.1
  have hNCh : N ⊆ Ch h := union_subset inter_subset_left hN2Ch
  -- integrability
  have hs2i : IntegrableOn (fun ω => s ω ^ 2) (Ch h) := by
    refine (integrableOn_const (C := Sinf ^ 2) hcpt.measure_lt_top.ne).mono'
      (hs_meas.pow_const 2).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsinf ω) 2
  have heb2i : IntegrableOn (fun ω => eb ω ^ 2) (Ch h) := (hebc.pow 2).continuousOn.integrableOn_compact hcpt
  set Eρ := ∫ ω in N1, (s ω ^ 2 + eb ω ^ 2)
  have hsei : IntegrableOn (fun ω => s ω ^ 2 + eb ω ^ 2) N1 :=
    (hs2i.add heb2i).mono_set inter_subset_left
  have hEρ0 : 0 ≤ Eρ := setIntegral_nonneg hN1m fun ω _ => by positivity
  -- `∫_{C_h ∩ B(0,ρ)} s² ≤ E_ρ`
  have hρint : ∫ ω in Ch h ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ := by
    have hsub : Ch h ∩ Metric.ball (0 : E) ρ ⊆ N1 :=
      inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith))
    calc ∫ ω in Ch h ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ ∫ ω in N1, s ω ^ 2 :=
          setIntegral_mono_set (hs2i.mono_set inter_subset_left) (Eventually.of_forall fun ω => sq_nonneg _)
            (Eventually.of_forall hsub)
      _ ≤ Eρ := setIntegral_mono_on (hs2i.mono_set inter_subset_left) hsei hN1m fun ω _ => by
            have := sq_nonneg (eb ω); linarith
  -- `∫_N m̄_v² ≤ E_ρ + C_N|v|²h`
  have hNint : ∫ ω in N, eb ω ^ 2 ≤ Eρ + CN * V * h := by
    have hi1 : IntegrableOn (fun ω => eb ω ^ 2) N1 := heb2i.mono_set inter_subset_left
    have hi2 : IntegrableOn (fun ω => eb ω ^ 2) N2 := heb2i.mono_set hN2Ch
    have hU : ∫ ω in N, eb ω ^ 2 ≤ (∫ ω in N1, eb ω ^ 2) + ∫ ω in N2, eb ω ^ 2 := by
      rw [← integral_add_measure hi1 hi2]
      exact integral_mono_measure (Measure.restrict_union_le _ _) (Eventually.of_forall fun ω => sq_nonneg _)
        (hi1.integrable.add_measure hi2)
    have h1 : ∫ ω in N1, eb ω ^ 2 ≤ Eρ :=
      setIntegral_mono_on hi1 hsei hN1m fun ω _ => by have := sq_nonneg (s ω); linarith
    -- on the slab, (e4) at `2δ`
    have hbd : ∀ ω ∈ N2, eb ω ^ 2 ≤ q * V * Ce4s ^ 2 * h ^ d := by
      intro ω hω
      have hω' : WithLp.ofLp ω ∈ gridCube (d := d) h 0 \ gridCube h (2 * δ) := by
        have hm : ω ∈ (Ch h : Set E) \ Chd h (2 * δ) := by
          refine ⟨hN2Ch hω, fun h2 => hω.2 fun i => (h2 i).trans ?_⟩
          have e : (1 - 2 * δ) * π / h = T - δ * π / h := by simp only [T]; ring
          rw [e]; linarith
        rw [Ch_eq_preimage hh, Chd_eq_preimage hh] at hm; exact hm
      have heb : eb ω ≤ (∑ b, |v b|) * (Ce4s * h ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hCe4 b (2 * δ) (by positivity) (by linarith) n _ hω').trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |Ce4 c|) (fun c _ => abs_nonneg _)
          (Finset.mem_univ b))
      have hcs : (∑ b, |v b|) ^ 2 ≤ q * V := by
        have := sq_sum_abs_mul_le v (fun _ => (1 : ℝ)); simpa using this
      have hhd : (h ^ ((d : ℝ) / 2)) ^ 2 = h ^ d := by
        rw [← Real.rpow_natCast (h ^ ((d : ℝ) / 2)), ← Real.rpow_mul hh.le,
          show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast]
      calc eb ω ^ 2 ≤ ((∑ b, |v b|) * (Ce4s * h ^ ((d : ℝ) / 2))) ^ 2 :=
            pow_le_pow_left₀ (heb0 ω) heb 2
        _ = (∑ b, |v b|) ^ 2 * Ce4s ^ 2 * (h ^ ((d : ℝ) / 2)) ^ 2 := by ring
        _ ≤ q * V * Ce4s ^ 2 * h ^ d := by rw [hhd]; gcongr
    have hvol : volume.real N2 ≤ d * a * (2 * π / h) ^ (d - 1) := by
      have := volume_sbox_diff_le (d := d) (T := T) (b := a / 2) (by positivity) (by
        have : a / 2 ≤ δ * π / h := hha
        have e : T = (1 - δ) * π / h := rfl
        have : δ * π / h ≤ (1 - δ) * π / h := by
          apply div_le_div_of_nonneg_right _ hh.le; nlinarith
        linarith)
      refine this.trans ?_
      have hT2 : 2 * T ≤ 2 * π / h := by
        have : T ≤ π / h := by linarith
        have e : 2 * π / h = 2 * (π / h) := by ring
        linarith
      have := pow_le_pow_left₀ (by positivity) hT2 (d - 1)
      have e : 2 * (d : ℝ) * (a / 2) = d * a := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hfin2 : volume N2 ≠ ⊤ := (measure_mono hN2Ch).trans_lt hcpt.measure_lt_top |>.ne
    have h2 : ∫ ω in N2, eb ω ^ 2 ≤ CN * V * h := by
      calc ∫ ω in N2, eb ω ^ 2 ≤ ∫ ω in N2, q * V * Ce4s ^ 2 * h ^ d :=
            setIntegral_mono_on hi2 (integrableOn_const hfin2) hN2m hbd
        _ = volume.real N2 * (q * V * Ce4s ^ 2 * h ^ d) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ d * a * (2 * π / h) ^ (d - 1) * (q * V * Ce4s ^ 2 * h ^ d) :=
            mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = CN * V * h := by
            simp only [CN]
            rcases Nat.eq_zero_or_pos d with hd | hd
            · subst hd; simp
            · have e : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
              rw [e, div_pow]
              have : h ^ (d - 1) ≠ 0 := by positivity
              field_simp
    linarith
  -- cells
  have hrL : a * √d / 2 ≤ rL := by simp only [rL]; nlinarith
  have hcov : (Chd h δ \ Metric.ball (0 : E) ρ) ⊆ (⋃ k : (boxIdx d a ρ T), latticeCell d a k.1) ∪ N := by
    intro ω hω
    have hωCh : ω ∈ (Ch h : Set E) := Chd_subset_Ch hh hδ.le hω.1
    rw [hChds] at hω
    rcases sbox_subset_cells (ρ := ρ) ha hrL hω with h1 | h1 | h1
    · obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 h1
      exact Or.inl (mem_iUnion.2 ⟨⟨m, hm⟩, hωm⟩)
    · exact Or.inr (Or.inl ⟨hωCh, h1⟩)
    · exact Or.inr (Or.inr h1)
  have hcard : Fintype.card (boxIdx d a ρ T) = (boxIdx d a ρ T).card := Fintype.card_coe (boxIdx d a ρ T)
  have H6 := H5 (K := (boxIdx d a ρ T)) σ κ Tr hκ0 (fun k => latticeCell d a k.1)
    (fun k => lcPt d a k.1) (a ^ d) ρ N (fun k => latticeCell_measurableSet a _)
    (fun k _ l _ hkl => latticeCell_disjoint ha fun e => hkl (Subtype.ext e))
    (fun k => (cell_subset_sbox ha k.2).trans (by rw [hChs]; exact sbox_mono hTh)) (by positivity)
    (fun k => latticeCell_real_volume ha _) (fun k => latticeCell_volume_lt_top ha _)
    (fun k => by rw [hChds]; exact ((mem_boxIdx ha _).1 k.2).1)
    (fun k ω hω => (norm_sub_lcPt_le ha hω).trans hrL) (hN1m.union hN2m) hNCh hcov v s Sinf Eρ CN hs_meas hsm
    hsinf hoscR hoscr hσ hCN hNint hEρ0 hρint hTr
  rw [hcard] at H6
  refine le_trans (le_of_eq ?_) H6
  ring


theorem pc_lower_cells_grad_c {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) {Ce4 : Fin q → ℝ}
    (hCe4 : ∀ a δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (hs n) 0 \ gridCube (hs n) δ,
      Δ a n * Me a n ω ≤ Ce4 a * hs n ^ ((d : ℝ) / 2)) :
    ∃ Cδ, Cδ = C2 ^ 2 * (q * (∑ a, |Ce4 a|) ^ 2 * (2 * π) ^ d * d) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ a : ℝ, 0 < a → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R η : ℝ), 1 ≤ R → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ), 2 * R ≤ ρ → 2 * (√d * a) ≤ ρ →
        ∀ (σ : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)) → ℝ) (κ Tr : ℝ), 0 ≤ κ →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (s' : E → E →L[ℝ] ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖}, HasFDerivWithinAt s (s' y) {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖} y) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖},
            ‖s' y‖ ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v y * mEnv (hs n) 1 (WithLp.ofLp y)) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)),
            σ k = sQ (F (hs n)) s (hs n) χ (lcPt d a k.1) / Nk (F (hs n)) (hs n) χ (lcPt d a k.1)) →
          GaussianLean.R1.TraceLowerBound κ (a ^ d) η Tr σ →
          κ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * a),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * (a ^ d * (boxIdx d a ρ ((1 - δ) * π / hs n)).card * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ Tr := by
  have hp := Real.pi_pos
  -- the growth constant of `m̄_v`
  choose Ce1 hCe1 using fun b => (henv b).e1
  set Cg := ∑ b, |Ce1 b|
  have hCg : 0 ≤ Cg := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hCe1le : ∀ b, Ce1 b ≤ Cg := fun b =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |Ce1 c|) (fun c _ => abs_nonneg _)
      (Finset.mem_univ b))
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower_cells_c hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2 hCe4
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 a ha => ?_⟩
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ hδ4 a ha
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R η hR hη hη1 => ?_⟩
  have hsq := Real.sqrt_nonneg (d : ℝ)
  set rL := √d * a with hrL_def
  have hrL0 : 0 ≤ rL := by positivity
  set CR := C2 * Cg * (1 + R) ^ A * (1 + R) * R
  set Cr := C2 * Cg * (1 + rL) ^ A * (1 + rL) * rL
  obtain ⟨ε, hε, H4⟩ := H3 R CR Cr η (by linarith) (by positivity) (by positivity) hη hη1
  refine ⟨ε, hε, ?_⟩
  set c := δ * π / (R + rL + 1)
  have hc : 0 < c := by positivity
  filter_upwards [H4, hlim.eventually (ge_mem_nhds hc)] with n hn hnc
  intro ρ hρR hρr σ κ Tr hκ0 v s s' Sinf hs_meas hsm hsinf hd hb hσ hTr
  have hh := hpos n
  have hrδ : ∀ r, 0 ≤ r → r ≤ R + rL → r ≤ δ * π / hs n := by
    intro r hr0 hr
    rw [le_div_iff₀ hh]
    have : (R + rL + 1) * hs n ≤ (R + rL + 1) * c := mul_le_mul_of_nonneg_left hnc (by positivity)
    have e : (R + rL + 1) * c = δ * π := by simp only [c]; field_simp
    nlinarith
  set eb := envBar (fun a => Me a n) (fun a => Δ a n) v
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun b => hM0 b n) (fun b => hΔ0 b n) v
  have hgrow : ∀ ω ζ, eb (ω + ζ) ≤ Cg * (1 + ‖ζ‖) ^ A * eb ω :=
    envBar_growth hA (fun b => hΔ0 b n) (fun b x y => (hCe1 b n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCe1le b) (by positivity)) (hM0 b n x))) (fun b => hM0 b n) hCg v
  have hosc : ∀ r, 0 ≤ r → r ≤ R + rL → 2 * r ≤ ρ → ∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E,
      ‖ξ‖ ≤ r → |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
        C2 * Cg * (1 + r) ^ A * (1 + r) * r * (eb (lcPt d a k.1) * mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1))) := by
    intro r hr0 hr h2r k ξ hξ
    obtain ⟨hk, hkρ⟩ := (mem_boxIdx ha k.1).1 k.2
    exact osc_le_of_grad hC2 hCg hA heb0 hgrow hd hb hξ
      (segment_subset_Ch_ge_one hk hkρ hξ (hrδ r hr0 hr) h2r (by linarith))
  exact hn ρ σ κ Tr hκ0 v s Sinf hs_meas hsm hsinf
    (hosc R (by linarith) (by linarith) hρR) (hosc rL hrL0 (by linarith) hρr) hσ hTr


theorem pc_lower_construction1_c {F : ℝ → E → ℝ} {β Cf c0 CI Cg : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) {Ce4 : Fin q → ℝ}
    (hCe4 : ∀ a δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (hs n) 0 \ gridCube (hs n) δ,
      Δ a n * Me a n ω ≤ Ce4 a * hs n ^ ((d : ℝ) / 2)) :
    ∃ Cδ, Cδ = C2 ^ 2 * (q * (∑ a, |Ce4 a|) ^ 2 * (2 * π) ^ d * d) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R η η' : ℝ), 1 ≤ R → 0 < η → η ≤ 1 → 0 < η' →
      ∃ ρ0 : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ), ρ0 ≤ ρ → 2 * R ≤ ρ → 2 * (√d * (2 * π / L)) ≤ ρ →
      ∀ (J : Finset (Fin d → ℤ)), (∀ m, m ∉ J → χ (hs n • zE m) = 0) →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (s' : E → E →L[ℝ] ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖}, HasFDerivWithinAt s (s' y) {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖} y) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖},
            ‖s' y‖ ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v y * mEnv (hs n) 1 (WithLp.ofLp y)) →
          ((2 * π / L) ^ d)⁻¹ * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)⁻¹ *
              (1 + η' / (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2))⁻¹ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * (2 * π / L)),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * ((2 * π / L) ^ d * (boxIdx d (2 * π / L) ρ ((1 - δ) * π / hs n)).card *
                (CM * Sinf * hs n ^ Mx) ^ 2))) ≤
          (((gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J *
            (gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J).trace).re := by
  set aL := 2 * π / L with haL
  have haL0 : 0 < aL := by positivity
  set g0 := L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 with hg0def
  have hg0 : 0 < g0 := by
    have h4 := integral_taper_pow_pos hχ hne (p := 4) (by norm_num) (by decide)
    have h2 := integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
    positivity
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower_cells_grad_c hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2 hCe4
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 => ?_⟩
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ hδ4 aL haL0
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R η η' hR hη hη1 hη' => ?_⟩
  obtain ⟨ρ0, h3, hh3, H3'⟩ := taper_three hF hg hχ hne hδ (by linarith) a0 hL hsupp η' hη'
  obtain ⟨cl, hcl, hl0, hhl0, Hlow⟩ := taper_lower hF hχ hne hδ (by linarith)
  obtain ⟨ε, hε, H4⟩ := H3 R η hR hη hη1
  refine ⟨ρ0, ε, hε, ?_⟩
  filter_upwards [H4, hlim.eventually (ge_mem_nhds hh3), hlim.eventually (ge_mem_nhds hhl0),
    hlim.eventually (ge_mem_nhds one_pos)] with n hn hn3 hnl hn1
  intro ρ hρ0 hρR hρr J hJ v s s' Sinf hs_meas hsm hsinf hd hb
  set h := hs n
  have hh := hpos n
  set T := (1 - δ) * π / h
  have hmem : ∀ m ∈ boxIdx d aL ρ T, lcPt d aL m ∈ Chd h δ ∧ ρ ≤ ‖lcPt d aL m‖ := fun m hm =>
    (mem_boxIdx haL0 m).1 hm
  have hlat : ∀ m, lat L m = lcPt d aL m := fun m => rfl
  have hN : ∀ k : ↥(boxIdx d aL ρ T), 0 < Nk (F h) h χ (lcPt d aL k.1) := fun k =>
    lt_of_lt_of_le (mul_pos hcl ((hF.ratio h hh hn1).pos _)) (Hlow h hh hnl _ (hmem k.1 k.2).1)
  have hrow : ∀ k : ↥(boxIdx d aL ρ T), ∑ l : ↥(boxIdx d aL ρ T),
      (‖Pkl (F h) h χ (lcPt d aL k.1) (lcPt d aL l.1)‖ /
        Real.sqrt (Nk (F h) h χ (lcPt d aL k.1) * Nk (F h) h χ (lcPt d aL l.1))) ^ 2 ≤ g0 + η' := by
    intro k
    have := H3' h hh hn3 k.1 (by rw [hlat]; exact (hmem k.1 k.2).1)
      (by rw [hlat]; exact hρ0.trans (hmem k.1 k.2).2) (boxIdx d aL ρ T)
      (fun m hm => by rw [hlat]; exact (hmem m hm).1)
    simp only [hlat] at this
    rw [← Finset.sum_coe_sort (boxIdx d aL ρ T)] at this
    exact this
  have hTr := traceLowerBound_construction1 (K := ↥(boxIdx d aL ρ T)) (F := F h) (χ := χ) (J := J)
    (hF.ratio h hh hn1) hh hJ hs_meas hsinf (fun k => lcPt d aL k.1) hN g0 η' hg0 hη'.le hrow (aL ^ d)
    (pow_pos haL0 d) η hη
  have := hn ρ hρR hρr (fun k => sQ (F h) s h χ (lcPt d aL k.1) / Nk (F h) h χ (lcPt d aL k.1))
    (((aL ^ d)⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) _ (by positivity) v s s' Sinf hs_meas hsm hsinf hd hb
    (fun k => rfl) hTr
  exact this


/-- **`lem:pc-lower`** in the form printed: `Cδ` depends only on the (e4) constants of the envelope system, on `q` and `C₂` (and `d`), `C_τ` also on `δ, χ, F`,
`C_M` also on `M`; `tr(SΠSΠ) = Re tr(Σ⁻¹Σ'Σ⁻¹Σ')`; the factor `(1+η'/g₀)⁻¹`, `η'` arbitrary for `ρ ≥ ρ₀(η')`, `h` small, is `1 + o(1)`, uniform in `v`, `s`;
`((2π/L)^d)⁻¹g₀⁻¹ = |D|eff(χ)/(2π)^d` (`L^d(∫χ⁴)/(∫χ²)² = g₀`). -/
theorem pc_lower_paper {F : ℝ → E → ℝ} {β Cf c0 CI Cg : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) {Ce4 : Fin q → ℝ}
    (hCe4 : ∀ a δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (hs n) 0 \ gridCube (hs n) δ,
      Δ a n * Me a n ω ≤ Ce4 a * hs n ^ ((d : ℝ) / 2)) (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R η η' : ℝ), 1 ≤ R → 0 < η → η ≤ 1 → 0 < η' →
      ∃ ρ0 : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ), ρ0 ≤ ρ → 2 * R ≤ ρ → 2 * (√d * (2 * π / L)) ≤ ρ →
      ∀ (J : Finset (Fin d → ℤ)), (∀ m, m ∉ J → χ (hs n • zE m) = 0) →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (s' : E → E →L[ℝ] ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖}, HasFDerivWithinAt s (s' y) {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖} y) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖},
            ‖s' y‖ ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v y * mEnv (hs n) 1 (WithLp.ofLp y)) →
          ((2 * π / L) ^ d)⁻¹ * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)⁻¹ *
              (1 + η' / (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2))⁻¹ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (C2 ^ 2 * (q * (∑ a, |Ce4 a|) ^ 2 * (2 * π) ^ d * d) * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * (2 * π / L)),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              CM * η⁻¹ * hs n ^ (2 * Mx - d) * Sinf ^ 2) ≤
          (((gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J *
            (gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J).trace).re := by
  obtain ⟨Cδ, rfl, H⟩ := pc_lower_construction1_c hF hg hχ hne a0 hL hsupp hA hpos hlim henv hM0 hMc hΔ0 hC2 hCe4
  obtain ⟨Cτ, hCτ, H⟩ := H δ hδ hδ4
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H⟩ := H Mx hMx
  have hp := Real.pi_pos
  set a := 2 * π / L with ha
  have ha0 : 0 < a := by positivity
  set B := a ^ d * (2 * (π / a) + 3) ^ d with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨3 * B * CM ^ 2, by positivity, fun R η η' hR hη hη1 hη' => ?_⟩
  obtain ⟨ρ0, ε, hε, H⟩ := H R η η' hR hη hη1 hη'
  refine ⟨ρ0, ε, hε, ?_⟩
  filter_upwards [H, hlim.eventually (ge_mem_nhds one_pos)] with n Hn hn1 ρ h1 h2 h3 J hJ v s s' Sinf hsm hsb hsi hd hdb
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) ?_) (Hn ρ h1 h2 h3 J hJ v s s' Sinf hsm hsb hsi hd hdb)
  · have hh := hpos n
    have hT : 0 ≤ (1 - δ) * π / hs n := by have : 0 ≤ 1 - δ := by linarith
                                           positivity
    have hc := card_boxIdx_le (d := d) (ρ := ρ) ha0 hT
    have hc' : a ^ d * ((boxIdx d a ρ ((1 - δ) * π / hs n)).card : ℝ) * hs n ^ d ≤ B := by
      have e1 : (2 * ((1 - δ) * π / hs n / a) + 3) * hs n ≤ 2 * (π / a) + 3 := by
        have e2 : (2 * ((1 - δ) * π / hs n / a) + 3) * hs n = 2 * ((1 - δ) * (π / a)) + 3 * hs n := by field_simp
        have h5 : (1 - δ) * (π / a) ≤ 1 * (π / a) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [e2]; linarith
      calc a ^ d * ((boxIdx d a ρ ((1 - δ) * π / hs n)).card : ℝ) * hs n ^ d
          ≤ a ^ d * (2 * ((1 - δ) * π / hs n / a) + 3) ^ d * hs n ^ d := by gcongr
        _ = a ^ d * ((2 * ((1 - δ) * π / hs n / a) + 3) * hs n) ^ d := by rw [mul_pow]; ring
        _ ≤ B := by rw [hB]; gcongr
    have e : hs n ^ (2 * Mx - d) = (hs n ^ Mx) ^ 2 * (hs n ^ d)⁻¹ := by
      rw [Real.rpow_sub hh, Real.rpow_natCast, mul_comm (2 : ℝ), Real.rpow_mul hh.le, div_eq_mul_inv]
      norm_num
    have hhd : 0 < hs n ^ d := by positivity
    have h6 : a ^ d * ((boxIdx d a ρ ((1 - δ) * π / hs n)).card : ℝ) ≤ B * (hs n ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hhd]; exact hc'
    rw [e]
    calc η⁻¹ * (3 * (a ^ d * ((boxIdx d a ρ ((1 - δ) * π / hs n)).card : ℝ) * (CM * Sinf * hs n ^ Mx) ^ 2))
        ≤ η⁻¹ * (3 * ((B * (hs n ^ d)⁻¹) * (CM * Sinf * hs n ^ Mx) ^ 2)) := by gcongr
      _ = 3 * B * CM ^ 2 * η⁻¹ * ((hs n ^ Mx) ^ 2 * (hs n ^ d)⁻¹) * Sinf ^ 2 := by ring
  · have h4 := integral_taper_pow_pos hχ hne (p := 4) (by norm_num) (by decide)
    have h2 := integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
    positivity


end RvKB
end PartC

