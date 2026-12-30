import MLEJets.Bridge.P1CorVerifyDPaper
import MLEJets.Bridge.P1CorVerifyCPaper
import MLEJets.Bridge.P1CorVerifyPeriodicCard

/-!
# `cor:verify`(b) at paper level: periodic designs, any `q`, with nuisance, and `thm:main1`(b)

Paper: `supp/part1.tex`, Corollary `cor:verify`(b) (l.251-252): "*Periodic designs*, under the nondegeneracy and
identifiability conditions of Theorem `thm:gdperiodic`, with `Γₙ` converging to the normalised multivariate Whittle
information"; proof l.417-421 ((b): l.420-421); Theorem `thm:gdperiodic` (l.443-448: Assumptions A-B, Assumption C for `Ĩ^per_h`, and
for maximum likelihood "the analogue of Assumption D", `∫_{C_{h,Λ}}tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ}-I)²} ≥ c|Δ_h⁻¹(ϑ-ϑ₀)|²-C`
on `Θ`); its proof l.490-498. Assumptions A-C: `supp/part3.tex` l.32-56.

* `P1ScoreLocal'.BnPerL`: the paper's `B_n(ϑ) = ∫_{C_{h,Λ}}tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ}-I)²}` for `P : P1ScoreLocal'`
  (`f_ϑ = f_{ϑ,η₀}`).
* **`P1ScoreLocal'.cor_verify_b_paper`**: on the Part 1 model of `genmle_paper_F5` (the `retΘ` extension `Pe` of
  `P : P1ScoreLocal' q N d`, any `q`, nuisance `η ∈ N`), on a full periodic design: `Δ_h(Iₙ-Ĩ^per_h)Δ_h → 0`,
  `Δ_hIₙΔ_h → Γ^per`, `ΔₙIₙΔₙ → Γ^per` (`Δₙ = diag(Iₙ)^{-1/2}`, the `Γₙ` of `ass:info`), `ass:info`, `ass:ident`
  (full `IdentAss`), and both clauses of `thm:main1`(b).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower GaussianLean.R1

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

/-- **The paper's `B_n(ϑ)`** (`supp/part1.tex` l.445): `∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} − I)²} dω`, with
`f_ϑ = f_{ϑ,η₀}` in coordinates `ℝ^d`. -/
def BnPerL (Pat : PerPattern d p) (h : ℝ) (θ : Fin q → ℝ) : ℝ :=
  ∫ ω in Pat.cell h, (((Pat.G h P.f0L ω)⁻¹ * Pat.G h (P.fθL θ) ω - 1) *
    ((Pat.G h P.f0L ω)⁻¹ * Pat.G h (P.fθL θ) ω - 1)).trace.re

/-- **Gradient of the score symbol from (B2), on `E = ℝ^d`** (the `E`-version of `score_hasFDerivAt_B2`): if
`∇_ω log f_ϑ = L` with `|L| ≤ A(1+|ω|)⁻¹` and `∇_ω ∂_af_ϑ = G` with `|G| ≤ A w_a (1+|ω|)⁻¹ f_ϑ`, then `s_{ϑ,a}` is
differentiable in `ω` with `|∇_ω s_{ϑ,a}| ≤ A(1+C_ℓ) w_a w_1`. -/
lemma score_hasFDerivAt_B2_E {θ : Fin q → ℝ} (hθ : θ ∈ P.U) (a : Fin q) {w : E}
    {L G : E →L[ℝ] ℝ} {AL : ℝ} (hAL : 0 ≤ AL)
    (hL : HasFDerivAt (P.ℓ θ P.η0) L w) (hLb : ‖L‖ ≤ AL * (1 + ‖w‖)⁻¹)
    (hG : HasFDerivAt (fun w' : E => P.Dℓ θ P.η0 w' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 w')) G w)
    (hGb : ‖G‖ ≤ AL * wN (P.γ a) ‖w‖ * (1 + ‖w‖)⁻¹ * Real.exp (P.ℓ θ P.η0 w)) :
    ∃ S : E →L[ℝ] ℝ, HasFDerivAt (fun w' : E => P.Dℓ θ P.η0 w' (Pi.single a 1)) S w ∧
      ‖S‖ ≤ AL * (1 + P.Cℓ) * (GaussianLean.R1.wP (P.γ a) w * GaussianLean.R1.wP 1 w) := by
  have he : HasFDerivAt (fun w' : E => Real.exp (-P.ℓ θ P.η0 w')) (Real.exp (-P.ℓ θ P.η0 w) • -L) w :=
    hL.neg.exp
  have hp : HasFDerivAt (fun w' : E => P.Dℓ θ P.η0 w' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 w') *
      Real.exp (-P.ℓ θ P.η0 w'))
      ((P.Dℓ θ P.η0 w (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 w)) • (Real.exp (-P.ℓ θ P.η0 w) • -L) +
        Real.exp (-P.ℓ θ P.η0 w) • G) w := hG.mul he
  have hfun : (fun w' : E => P.Dℓ θ P.η0 w' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 w') *
      Real.exp (-P.ℓ θ P.η0 w')) = fun w' => P.Dℓ θ P.η0 w' (Pi.single a 1) := by
    funext w'; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hfun] at hp
  refine ⟨_, hp, ?_⟩
  have hwP : ∀ γ : ℝ, GaussianLean.R1.wP γ w = wN γ ‖w‖ := fun γ => by
    unfold GaussianLean.R1.wP wN; rw [abs_norm]
  rw [hwP, hwP, wN_one_eq (norm_nonneg _)]
  set ℓw := P.ℓ θ P.η0 w
  set s := P.Dℓ θ P.η0 w (Pi.single a 1)
  set u := (1 + ‖w‖)⁻¹
  set wa := wN (P.γ a) ‖w‖
  have hs : |s| ≤ P.Cℓ * wa := P.b1 θ hθ P.η0 P.η0_mem a _
  have hexp : Real.exp ℓw * Real.exp (-ℓw) = 1 := by rw [← Real.exp_add]; simp
  have hu : 0 ≤ u := inv_nonneg.2 (by positivity)
  have hwa : 0 ≤ wa := wN_nonneg _ _
  have hC := P.Cℓ_nonneg
  have h1 : ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L)‖ = |s| * ‖L‖ := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos (-ℓw))]
    calc |s| * Real.exp ℓw * (Real.exp (-ℓw) * ‖L‖) = |s| * (Real.exp ℓw * Real.exp (-ℓw)) * ‖L‖ := by ring
      _ = _ := by rw [hexp, mul_one]
  have h2 : ‖Real.exp (-ℓw) • G‖ = Real.exp (-ℓw) * ‖G‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L) + Real.exp (-ℓw) • G‖
      ≤ ‖(s * Real.exp ℓw) • (Real.exp (-ℓw) • -L)‖ + ‖Real.exp (-ℓw) • G‖ := norm_add_le _ _
    _ = |s| * ‖L‖ + Real.exp (-ℓw) * ‖G‖ := by rw [h1, h2]
    _ ≤ (P.Cℓ * wa) * (AL * u) + Real.exp (-ℓw) * (AL * wa * u * Real.exp ℓw) := by
        refine add_le_add (mul_le_mul hs hLb (norm_nonneg _) (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left hGb (Real.exp_pos _).le
    _ = AL * (1 + P.Cℓ) * (wa * u) := by
        have : Real.exp (-ℓw) * (AL * wa * u * Real.exp ℓw) = AL * wa * u * (Real.exp ℓw * Real.exp (-ℓw)) := by
          ring
        rw [this, hexp]; ring

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(b), periodic designs, at paper level** (`supp/part1.tex` l.251-252, proof l.420-421;
`thm:gdperiodic` l.443-448 and its proof l.449-498).

Model: `P : P1ScoreLocal' q N d` (any number `q` of jet coordinates, nuisance `η ∈ N`; `ass:ellip` at the truth and
`ass:score`(a) on `Θ' × H'` = `P.U × P.H'`, i.e. Assumptions A-B(B1) of `supp/part3.tex` l.32-39 with the
nuisance), its `retΘ` extension `Pe` (equal to `P` with all derivatives near `Θ × (H' ∩ B(η₀,R))`), observed on the
full periodic design `T_h = {h(x_r+λ)} ∩ D` of the pattern `Pat` (`supp/part1.tex` l.435-436). Hypotheses → paper:
* `Pat, hD`: a periodic pattern, offsets distinct modulo `Λ` (l.435);
* `Dd`: `D` bounded with `|∂D| = 0` and nonempty interior (`supp/notation.tex` l.3);
* design: `h → 0`, `h ∈ (0,1]` (`supp/notation.tex` l.3); `x n j = h(x_{r_j} + Bλ_j) ∈ D`, distinct (`hx`), every pattern point in `D°` is a
  design point (`hfull`, "`T_h = {h(x_r+λ)} ∩ D`"); `Kₙ ≥ 1` (`hK1`; `Kₙ → ∞` is derived, `periodic_card_tendsto`);
* `hC2`: `ϑ ↦ f_ϑ` is `C²` (Assumption B, l.37);
* `hdf, hbf, hdg, hbg`: (B2) at the truth (l.40): `f₀`, `∂_af₀` are `C¹` in `ω` with
  `|∇_ωf₀| ≤ C(1+|ω|)⁻¹f₀`, `|∇_ω∂_af₀| ≤ Cw_a(1+|ω|)⁻¹f₀`;
* `hγd`: `γ_a ≤ d/2` (Assumption B, l.37);
* `hC, hΓ, hW`: Assumption C for `Ĩ^per_h` (`thm:gdperiodic` l.444-445: `Ĩ^per_{h,jj} ≥ c∫_{C_{h,Λ}}m_j²`,
  `Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`, `Δ_h = diag(Ĩ^per_h)^{-1/2}`) — the "nondegeneracy conditions";
* `hIDp`: the "analogue of Assumption D" (l.446) verbatim, `B_n(ϑ) ≥ c|Δ_h⁻¹(ϑ-ϑ₀)|² - C` on `Θ` — the
  "identifiability condition";
* `Lω, hLd, hLdiff`: (B2) on `Θ` (l.40, used away from `ϑ₀` "in the likelihood part of Theorem `thm:gdperiodic`",
  `supp/part3.tex` l.43-46), in the integrated form `|∇_ω log f_ϑ − ∇_ω log f_{ϑ₀}| ≤ A∑_a|ϑ_a−ϑ₀_a|w_aw_1`, `ω ≠ 0`
  (`cor_verify_b_paper_B2` derives it from the pointwise (B2));
* `Θ` compact convex with `ϑ₀` in its interior, `Θ ⊆ Θ'` (`supp/part3.tex` l.29-30: a compact box);
* `H`: `H ⊆ H'`, compact, convex, `η₀ ∈ H`, nonempty interior (`ass:ident`, `supp/notation.tex` l.59; with a
  nuisance, `thm:gdperiodic` l.447 "under Assumption H(i)" = `ass:score` on `Θ' × H'`), `H ⊆ B(η₀,R)` (radius of the
  extension), `η* ∈ H`.
Conclusions (`Iₙ` the Fisher information of the data at the truth, `Δ_h = diag(Ĩ^per_h)^{-1/2}`):
1. `Δ_h(Iₙ - Ĩ^per_h)Δ_h → 0` (`thm:gdperiodic`, l.445);
2. `Δ_hIₙΔ_h → Γ^per`; 3. `ΔₙIₙΔₙ → Γ^per` with `Δₙ = diag(Iₙ)^{-1/2}` ("`Γₙ` converging to the normalised
   multivariate Whittle information");
4. `ass:info`; 5. `ass:ident` (`IdentAss`);
6.-7. `thm:main1`(b) (`genmle_paper_F5`): with the nuisance fixed at `η*` or maximised over `H`, every maximiser
   selection has `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands and attains the minimax bound under every `P_{ϑ₀,η}`,
   `η ∈ H`; with dense design points, `η̂` converges to the maximisers of the field likelihood. -/
theorem cor_verify_b_paper (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    (hC2 : P.ScoreC2) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ
      (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerL Pat (h n) θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ Dd (P1ScoreFamily.fieldO (Pe) K x hx Dd)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a =>
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)
    (∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ K x hx n a b -
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ K x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn K x hx n a * (Pe).Iθ K x hx n a b * (Pe).Δn K x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 Dd ((Pe).Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  intro M Δh
  have hKt : Tendsto K atTop atTop := periodic_card_tendsto hd Pat hDi hK1 h hh hh0 r lam hfull
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  obtain ⟨εm, hεm, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU hθ0
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
  have hΘU' : Θ ⊆ (Pe).U := hΘW
  have hγd' : ∀ a, 2 * (Pe).γ a ≤ d := hγd
  have hℓ : ∀ θ ∈ Θ, (Pe).ℓ θ (Pe).η0 = P.ℓ θ P.η0 := fun θ hθ => funext (P.ret_ℓ_eq Dr hR (hΘW hθ))
  have hℓ0 : (Pe).ℓ (Pe).θ0 (Pe).η0 = P.ℓ P.θ0 P.η0 := hℓ P.θ0 hθ0
  have hf : (Pe).f0R = P.f0L := P.ret_f0R Dr hR
  have hg : (Pe).g0R = P.g0L := P.ret_g0R Dr hR
  have hsc : ∀ a y, (Pe).sc a y = P.Dℓ P.θ0 P.η0 y (Pi.single a 1) := fun a y => ret_sc_q P Dr hR a y
  have hfθ : ∀ θ ∈ Θ, (Pe).fThR θ = P.fθL θ := fun θ hθ => by
    funext v; unfold P1ScoreFamily.fThR fθL; rw [hℓ θ hθ]
  have hBn : ∀ n, ∀ θ ∈ Θ, (Pe).BnPerθ Pat (h n) θ = P.BnPerL Pat (h n) θ := fun n θ hθ => by
    unfold P1ScoreFamily.BnPerθ BnPerL; rw [hf, hfθ θ hθ]
  have hgfun : ∀ a, (fun y => (Pe).sc a y * Real.exp ((Pe).ℓ (Pe).θ0 (Pe).η0 y)) =
      fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y) := fun a => by
    funext y; rw [hsc, hℓ0]
  have hLd' : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt ((Pe).ℓ θ (Pe).η0) (Lω θ ω) ω := fun θ hθ ω hω => by
    rw [hℓ θ hθ]; exact hLd θ hθ ω hω
  have hH' : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  obtain ⟨hconv, hinfo, hid⟩ := (Pe).cor_verify_b_periodic_paper_ident hd Pat hD hDb hfr hDi hCB
    (by rw [hℓ0]; exact hdf) (by rw [hℓ0]; exact hbf)
    (fun a => by rw [hgfun a]; exact hdg a) (fun a => by rw [hgfun a, hℓ0]; exact hbg a) hγd' K x hx h
    hh hh1 hh0 r lam hxe hxD hfull (by rw [hf, hg]; exact hC) hΓ (by rw [hf, hg]; exact hW) hΘU' Dd
    ((Pe).fieldO K x hx Dd)
    (by
      obtain ⟨c, C, hc, hev⟩ := hIDp
      refine ⟨c, C, hc, hev.mono fun n hn θ hθ => ?_⟩
      rw [hf, hg, hBn n θ hθ]; exact hn θ hθ)
    hθ0 Lω hLd' hLdiff hH' hHc hHv hη₀ hint
  rw [hf, hg] at hconv
  set Ip : ℕ → Fin q → ℝ := fun n a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a with hIp
  have hevpos : ∀ᶠ n in atTop, ∀ a, 0 < Ip n a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  set Δ' : ℕ → Fin q → ℝ := fun n a => if 0 < Ip n a then Δh n a else 1 with hΔ'
  have hΔ'pos : ∀ n a, 0 < Δ' n a := fun n a => by
    simp only [hΔ']; split_ifs with h1
    · exact rpow_pos_of_pos h1 _
    · exact one_pos
  have hΔ'ev : ∀ᶠ n in atTop, ∀ a, Δ' n a = Δh n a := hevpos.mono fun n hn a => by
    simp only [hΔ', hn a, ite_true]
  have hgridA : ∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ K x hx n a b -
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b) * Δh n b) atTop (𝓝 0) := by
    intro a b
    have := (hconv a b).sub (hW a b)
    rw [sub_self] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Δh]; ring
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hevpos.mono fun n hn => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hn a)).symm
  have hconvΔ' : ∀ a b, Tendsto (fun n => Δ' n a * (Pe).Iθ K x hx n a b * Δ' n b) atTop (𝓝 (Γ a b)) :=
    fun a b => (hconv a b).congr' (hΔ'ev.mono fun n hn => by
      show _ = Δ' n a * _ * Δ' n b; rw [hn a, hn b])
  obtain ⟨-, hconv'⟩ := rescale_diag hΔ'pos hconvΔ' hdiag
  have hml := genmle_paper_F5 P hR hx (Dset := Dd) hΘc hΘcv hΘU hΘ hC2 hDb hxD hK1 hKt hγd hinfo hid hH hHR hηs
  exact ⟨hgridA, hconv, hconv', hinfo, hid, hml.1, hml.2⟩

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(b) with Assumption B (B2) in the paper's pointwise form** (`supp/part3.tex` l.36-41: "for all
`ϑ ∈ Θ'` and `ω ∈ ℝ^d` … (B2) `f_ϑ` and `∂_jf_ϑ` are `C¹` in `ω`, with `|∇_ωf_ϑ| ≤ C(1+|ω|)⁻¹f_ϑ` and
`|∇_ω∂_jf_ϑ| ≤ Cw_j(1+|ω|)⁻¹f_ϑ`"), required here on `Θ` only: `hLd, hLb` (`∇_ω log f_ϑ = ∇_ωf_ϑ/f_ϑ`, bounded by
`C(1+|ω|)⁻¹`), `hGd, hGb` (`∂_af_ϑ = s_{ϑ,a}f_ϑ`). The hypotheses `hdf, hbf, hdg, hbg` ((B2) at `ϑ₀`) and the
integrated bound `hLdiff` of `cor_verify_b_paper` are derived (`score_hasFDerivAt_B2_E`, `ldiff_of_scoreGrad_E`).
All other hypotheses and the conclusions are those of `cor_verify_b_paper`. -/
theorem cor_verify_b_paper_B2 (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerL Pat (h n) θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ‖Lω θ ω‖ ≤ AL * (1 + ‖ω‖)⁻¹)
    (Gω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hGd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 ω')) (Gω θ a ω) ω)
    (hGb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      ‖Gω θ a ω‖ ≤ AL * wN (P.γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp (P.ℓ θ P.η0 ω))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ Dd (P1ScoreFamily.fieldO (Pe) K x hx Dd)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a =>
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)
    (∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ K x hx n a b -
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ K x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn K x hx n a * (Pe).Iθ K x hx n a b * (Pe).Δn K x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 Dd ((Pe).Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hCl := P.Cℓ_nonneg
  have hS : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 → ∃ S : E →L[ℝ] ℝ,
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) S ω ∧
      ‖S‖ ≤ AL * (1 + P.Cℓ) * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω) :=
    fun θ hθ a ω _ => P.score_hasFDerivAt_B2_E (hΘU hθ) a hAL (hLd θ hθ ω) (hLb θ hθ ω) (hGd θ hθ a ω)
      (hGb θ hθ a ω)
  have hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω - Lω P.θ0 ω‖ ≤
      AL * (1 + P.Cℓ) * ∑ a, |θ a - P.θ0 a| * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω) :=
    fun θ hθ ω hω => P.ldiff_of_scoreGrad_E hΘcv hΘU hθ0 Lω (fun θ' hθ' ω' _ => hLd θ' hθ' ω')
      (by positivity) hS hθ hω
  have hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x := fun x =>
    (hLd P.θ0 hθ0 x).exp.differentiableAt
  have hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      AL * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x) := fun x => by
    rw [(hLd P.θ0 hθ0 x).exp.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left (hLb P.θ0 hθ0 x) (Real.exp_pos (P.ℓ P.θ0 P.η0 x)).le
    linarith
  have hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ
      (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) x := fun a x =>
    (hGd P.θ0 hθ0 a x).differentiableAt
  have hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) *
      Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤ AL * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x) :=
    fun a x => by rw [(hGd P.θ0 hθ0 a x).fderiv]; exact hGb P.θ0 hθ0 a x
  exact P.cor_verify_b_paper hR hΘc hΘcv hΘU hΘ hd Pat hD hDb hfr hDi hC2 hAL hdf hbf hdg hbg hγd hx hK1 h hh hh1
    hh0 r lam hxe hxD hfull hC hΓ hW hIDp Lω (fun θ hθ ω _ => hLd θ hθ ω) hLdiff hH hHR hHc hHv hη₀ hint hηs

end Main

end P1ScoreLocal'

end MLEJets.Bridge
