import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.P1FieldIvModel

/-!
# `lem:gdkl` in paper form

Paper: `supp/part1.tex` l.387-389 (`lem:gdkl`): "Under Assumptions `ass:design` and `ass:L`, with
`r_ϑ = f_ϑ/f_{ϑ₀} - 1` and `u = Δₙ⁻¹(ϑ - ϑ₀)`, `tr{(Πr_ϑΠ)²} ≥ c|u|² - C` for all `ϑ ∈ Θ` and large `n`."

Lean: on the model of `cor_verify_a_paper` (`P : P1ScoreLocal'`, the box `Θ = [lo,hi]`, the extension `Pe` along
`retΘ`, the design `x (n+1)` of `n+1` points), `tr{(Πr_ϑΠ)²}` is `P1ScoreFamily.trG Pe … n u_n(ϑ)` where
`u_n(ϑ) = diag(Iₙ)^{1/2}(ϑ - ϑ₀)` is the model's local parameter of `ϑ` (`p3Loc ϑ₀ Δ u_n(ϑ) = ϑ`), `trG = tr(E²)`,
`E = ΠR_{u,η₀}Π` for the square-root `L²` representation, i.e. `R = r_ϑ` on the spectral side.

* `gdkl_model_53y`: `trG n u ≥ c‖u‖² - C` on `Uₙ = Δ⁻¹(Θ - ϑ₀)` in the model's norming `Δ = diag(Iₙ)^{-1/2}`: from
  `identAss_ret_multi` (`KL ≥ c‖u‖² - C`), the (F1) bound on `𝒰ₙ ⊇ Uₙ` (`verifyLemma_model`, `VerifyLemma.global`)
  and `klComparable_model` (`KL ≤ C' tr(E²)` under (F1)).
* **`lem_gdkl_paper_53y`**: the same with the paper's `Δₙ = gdlanDelta` (`diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`):
  `tr ≥ c‖Δₙ⁻¹(ϑ - ϑ₀)‖² - C` for all `ϑ ∈ Θ`, eventually; the change of norming uses
  `Δₙ,ₐ²I_{n,aa} → Γ_aa = 1` (the `hconv` conjunct of `cor_verify_a_multi`), so `Δₙ,ₐ/diag(Iₙ)^{-1/2}_a ≥ 1/2`
  eventually. (`‖·‖` is the sup norm; equivalent to the Euclidean norm up to `√(q+1)`, absorbed in `c`.)

Hypotheses: those of `cor_verify_a_paper` (ass:design, ass:L(i)–(iii) at the truth and the factorisation), without
the nuisance set, `ηs` and `hC2` (not needed here). No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.GdklR53y

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

/-- Sup-norm comparison from a coordinatewise one. -/
lemma norm_le_two_mul_53y {p : ℕ} (v w : Fin p → ℝ) (h : ∀ a, |v a| ≤ 2 * |w a|) : ‖v‖ ≤ 2 * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  exact (h a).trans (mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w a) (by norm_num))

/-- Pointwise change of norming: if `g ≥ 0` and `g I g ≥ 1/4`, then `|t/g| ≤ 2|t/(1/√I)|`. -/
lemma abs_div_le_53y {g I t : ℝ} (hg : 0 ≤ g) (h : 1 / 4 ≤ g * I * g) : |t / g| ≤ 2 * |t / (1 / √I)| := by
  have hg0 : 0 < g := by
    rcases hg.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; norm_num at h
  have hI : 0 < I := by
    by_contra hI; replace hI := not_lt.1 hI
    have : g * I * g ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hg hI; nlinarith
    linarith
  have hs : 1 / 2 ≤ g * √I := by
    have h1 : g * √I = √(g * I * g) := by
      rw [show g * I * g = g ^ 2 * I by ring, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg]
    rw [h1, show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h
  rw [div_div_eq_mul_div, div_one, abs_div, abs_of_pos hg0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg I),
    div_le_iff₀ hg0]
  nlinarith [abs_nonneg t]

lemma gdlanDelta_nonneg_53y {q : ℕ} (cD : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) (a : Option (Fin q)) :
    0 ≤ gdlanDelta cD A n a := by
  cases a <;> simp only [gdlanDelta] <;> positivity

lemma gdlanGamma_diag_53y {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (a : Option (Fin q)) :
    gdlanGamma A a a = 1 := by
  cases a with
  | none => rfl
  | some j =>
    show A j j / √(A j j * A j j) = 1
    rw [Real.sqrt_mul_self (hA.diag_pos).le, div_self (hA.diag_pos).ne']

end MLEJets.Bridge.GdklR53y

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open MLEJets.Bridge.GdklR53y

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`lem:gdkl`, paper form.** Hypotheses of `cor_verify_a_paper` (ass:design, ass:L) without the nuisance data.
Conclusions:
1. (model norming) `tr{(ΠR_uΠ)²} = trG n u ≥ c‖u‖² - C` for `u ∈ Uₙ = Δ⁻¹(Θ - ϑ₀)`, `Δ = diag(Iₙ)^{-1/2}`, eventually;
2. (paper norming, `lem:gdkl`) for some `c > 0`, `C`, eventually in `n`, for every `ϑ ∈ Θ`: the local parameter
   `u_n(ϑ) = (ϑ - ϑ₀)/Δ` of `ϑ` satisfies `p3Loc ϑ₀ Δ u_n(ϑ) = ϑ` and
   `tr{(Πr_ϑΠ)²} = trG n u_n(ϑ) ≥ c‖Δₙ⁻¹(ϑ - ϑ₀)‖² - C` with the paper's `Δₙ = gdlanDelta c_D 𝒜 (n+1)`. -/
theorem lem_gdkl_paper_53y (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Δ := Pe.Δn (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))
    let trE := P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Pe.locSet Δ (Icc lo hi) n, c * ‖u‖ ^ 2 - C ≤ trE n u) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ϑ ∈ Icc lo hi,
      p3Loc P.θ0 (Δ n) (fun a => (ϑ a - P.θ0 a) / Δ n a) = ϑ ∧
      c * ‖fun a => (ϑ a - P.θ0 a) / gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)‖ ^ 2 - C ≤
        trE n (fun a => (ϑ a - P.θ0 a) / Δ n a)) := by
  intro Pe cD Δ trE
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hΘproj : ∀ ϑ ∈ Icc lo hi, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Icc lo hi :=
    fun ϑ hϑ => box_proj (box_mem hbox) hϑ
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hscale : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω := fun ϑ hϑ ω =>
    hscale_of_factor (ℓ := fun ϑ => P.ℓ ϑ P.η0 ω) (fun t => G t ω) (fun ϑ hϑ => hfac ϑ hϑ ω) hΘproj ϑ hϑ
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcD : 0 < cD := by positivity
  have hmain := Pe.cor_verify_a_multi hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) (Icc lo hi) Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  obtain ⟨hττ, hconv, -⟩ := hmain
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  set Mo := P1ScoreFamily.model Pe K x' hx' (Icc lo hi) Dset (P1ScoreFamily.fieldO Pe K x' hx' Dset)
      (P1ScoreFamily.trG Pe K x' hx') (P1ScoreFamily.klG Pe K x' hx') (P1ScoreFamily.klM' Pe K x' hx')
  have hinfo : InfoAss Mo :=
    Pe.infoAss_gdlanDelta hd K x' hx' 1 (fun n => rfl) hγ0' hγ'
      hcD hA (Part1Lower.gramDir_symm σ) (fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)) _ Dset _ _ _ _
  have hH : ({P.η0} : Set N) ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have hHR : ({P.η0} : Set N) ⊆ Metric.ball P.η0 R := singleton_subset_iff.2 (Metric.mem_ball_self hR)
  have hint : (intrinsicInterior ℝ ({P.η0} : Set N)).Nonempty := by
    rw [intrinsicInterior_singleton]; exact singleton_nonempty _
  have hid : IdentAss Mo {P.η0} := P.identAss_ret_multi hR hd hx hΘc hΘcv hΘU hΘ hD hfr hvol hxD hdes hu hγ hdiff
    hgrad hσm hσb hlim hA hslow hΘproj hscale hH hHR isCompact_singleton (convex_singleton _)
    (mem_singleton _) hint
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0', mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ' j]; linarith
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΓ : GammaLink Mo := fun n => Pe.info_scale K x' hx' (Pe.Δn K x' hx') n Pe.η0
  have hnorm : Norming Mo := info_norming Mo hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (Pe.Jm_tendsto hKt hγd) hinfo
  have hV := Pe.verifyLemma_model hx' (O := Pe.fieldO K x' hx' Dset) (trE2 := Pe.trG K x' hx')
    (kl₁ := Pe.klG K x' hx') (kl₂ := Pe.klM' K x' hx') (Θ := Icc lo hi) hD (fun n j => hxD (n + 1) j) hK hΘ hΘU'
  have hH' : ({P.η0} : Set N) ⊆ Mo.H' := fun η hη => ⟨hH hη, hHR hη⟩
  obtain ⟨-, ⟨c1, C1, hc1, hF1⟩, -⟩ := hV.global {P.η0} {P.η0} hid hH' subset_rfl isClosed_singleton
    (singleton_nonempty _) Pe.ellipP Pe.scoreP hnorm
  obtain ⟨c', C', hc', hC', hcmp⟩ :=
    P1ScoreFamily.klComparable_model Pe K x' hx' (Icc lo hi) Dset (Pe.fieldO K x' hx' Dset) c1 C1 hc1
  obtain ⟨ck, Ck, hck, hkl⟩ := hid.2.2.2.2.2
  -- part 1
  have hUsub : ∀ n, Pe.locSet Δ (Icc lo hi) n ⊆ Pe.locSet Δ Pe.U n := by
    obtain ⟨ε, hε, hW⟩ := hΘU'
    intro n u hu'
    exact hW _ hu' _ (by simpa using hε)
  have part1 : ∀ᶠ n in atTop, ∀ u ∈ Pe.locSet Δ (Icc lo hi) n, ck / C' * ‖u‖ ^ 2 - Ck / C' ≤ trE n u := by
    filter_upwards [hF1, hkl] with n hn hkn u hu'
    have h1 := hkn u hu'
    have h2 := (hcmp n u (hn u (hUsub n hu') P.η0 (mem_singleton _))).2.1
    rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hC']
    calc ck * ‖u‖ ^ 2 - Ck ≤ _ := h1
      _ ≤ C' * Mo.trE2 n u := h2
      _ = trE n u * C' := by rw [mul_comm]; rfl
  refine ⟨⟨ck / C', Ck / C', div_pos hck hC', part1⟩, ⟨ck / C' / 4, Ck / C', by positivity, ?_⟩⟩
  -- part 2: change of norming
  set f := finSuccEquiv q
  have hdiag : ∀ a : Fin (q + 1), ∀ᶠ n in atTop, 1 / 4 ≤ gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a) *
      Pe.Iθ K x' hx' n a a * gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a) := by
    intro a
    have h := (hconv a a).comp (tendsto_add_atTop_nat 1)
    rw [gdlanGamma_diag_53y hA] at h
    exact h.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1))
  rw [← eventually_all] at hdiag
  filter_upwards [part1, hdiag] with n hn hdn ϑ hϑ
  have hΔ : ∀ a, Δ n a ≠ 0 := by
    intro a
    have := abs_div_le_53y (t := 1) (gdlanDelta_nonneg_53y cD _ (n + 1) (f a)) (hdn a)
    intro h0
    have h0' : Δ n a = 1 / √(Pe.Iθ K x' hx' n a a) := rfl
    rw [← h0', h0, div_zero, abs_zero, mul_zero] at this
    have hg : 0 < gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a) := by
      rcases (gdlanDelta_nonneg_53y cD (Part1Lower.gramDir σ) (n + 1) (f a)).lt_or_eq with h' | h'
      · exact h'
      · have := hdn a; rw [← h'] at this; norm_num at this
    have : 0 < |1 / gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a)| := by positivity
    linarith
  have hloc : p3Loc P.θ0 (Δ n) (fun a => (ϑ a - P.θ0 a) / Δ n a) = ϑ := by
    funext a
    simp only [p3Loc, Pi.add_apply]
    rw [mul_div_cancel₀ _ (hΔ a)]; ring
  refine ⟨hloc, ?_⟩
  have hmem : (fun a => (ϑ a - P.θ0 a) / Δ n a) ∈ Pe.locSet Δ (Icc lo hi) n := by
    show p3Loc Pe.θ0 (Δ n) (fun a => (ϑ a - P.θ0 a) / Δ n a) ∈ Icc lo hi
    rw [show p3Loc Pe.θ0 (Δ n) (fun a => (ϑ a - P.θ0 a) / Δ n a) = ϑ from hloc]; exact hϑ
  have hcmpn := norm_le_two_mul_53y (fun a => (ϑ a - P.θ0 a) /
      gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a)) (fun a => (ϑ a - P.θ0 a) / Δ n a)
    (fun a => abs_div_le_53y (gdlanDelta_nonneg_53y cD _ (n + 1) (f a)) (hdn a))
  have h1 := hn _ hmem
  have hsq : ‖fun a => (ϑ a - P.θ0 a) / gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (f a)‖ ^ 2 ≤
      4 * ‖fun a => (ϑ a - P.θ0 a) / Δ n a‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hcmpn 2
    nlinarith
  have hc0 : 0 ≤ ck / C' := (div_pos hck hC').le
  nlinarith

end MLEJets.Bridge.P1ScoreLocal'
