import MLEJets.Bridge.P1CorVerifyDPaper

/-!
# `cor:verify`(d), known smoothness: `ass:info` from the paper's hypotheses for that claim only

Paper: `supp/part1.tex` l.257-258 (`cor:verify`(d): "under Assumptions `ass:ellip` and `ass:scorebounds`, for every
jet satisfying the nondegeneracy condition of Assumption `ass:nlnondeg` (Proposition `prop:quorders`) …,
Assumption `ass:info` holds"), `ass:quasi` l.602-605 (first part), `prop:quorders` l.613-636 (last sentence: "With
the smoothness known, the first part of Assumption `ass:quasi` suffices for Assumption `ass:info`"; proof,
*Assumption `ass:info`*: the lower bound uses only the first part of `ass:quasi`, the upper bound
`I_{n,aa} ≤ C∫_{|ω|≤n^{1/d}}m_a²` holds for every design); `supp/part2.tex` `ass:nlnondeg` l.94-98 (which contains
`ass:tr-density`, in particular (ii), `SlowVar f₀`).

Review 51o, blocking issue 1: `ass:info` for (d) with known smoothness was only proved together with `ass:nlglobal`,
`C²` and the `H` data. Here it is proved from exactly the hypotheses of the paper's claim:

* **`P1ScoreFamily.cor_verify_d_info_51r`**: for any `P : P1ScoreFamily` (`ass:ellip`, `ass:score`(a)/
  `ass:scorebounds` at the truth are fields) and any `Θ`, `Dset`, `O`, `trE2`, `kl₁`, `kl₂` (none enters `ass:info`):
  `InfoAss` on the concrete model from `2γ_a ≤ d`, `SlowVar f₀`, `|∇s_a| ≤ Cw_{γ_a+1}`, `hbl`, `hgr`
  (`ass:nlnondeg`), a design of `Kₙ → ∞` distinct points of a bounded `D`, and the fill-distance bound on a `K₂` with
  nonempty interior (first part of `ass:quasi`). Proof: `quPbInputs_concrete` (Construction 3) +
  `quorders_lower` (lower bound), `Iθ_diag_le_Jm` (Bessel bound, every design), `quorders_assInfo`.
* **`P1ScoreLocal'.cor_verify_d_info_paper_51r`**: the same on the model of `cor_verify_d_paper` (the `retΘ`
  extension `Pe` of `P : P1ScoreLocal'`), with the `ass:nlnondeg` data stated for `P` itself. No `ass:nlglobal`, no
  `C²`, no `H`. (`Θ` and `R` only name the model.)
* **`P1ScoreLocal'.cor_verify_d_paper_51r`**: `cor:verify`(d), known smoothness: `InfoAss` from the hypotheses
  above, and, under in addition `C²`, `ass:nlglobal` (`hLd, hLb, hSd, hSb, hglob`) and the `H` data of `ass:ident`
  (the paper's hypotheses for `prop:quident` and `thm:main1`(b)), `IdentAss` and the ML clauses of `thm:main1`(b)
  (from `cor_verify_d_paper`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Skeleton.LK MLEJets.Part1Lower GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wR" => GaussianLean.R1.wP

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d)

/-- **`cor:verify`(d), known smoothness, `ass:info` (`prop:quorders`)** on the concrete model of a Part 1 family,
from `ass:nlnondeg` (`hγd`, `hslow` = `ass:tr-density`(ii), `hdiff`, `hgrad`, `hbl`, `hgr`; the power bounds on `f₀`
and `|s_a| ≤ Cw_{γ_a}` are fields of `P`) and the first part of `ass:quasi` (`hK₂`, `hfill`), on a design of
`Kₙ → ∞` distinct points of a bounded `D`. `Θ`, `Dset`, `O`, `trE2`, `kl₁`, `kl₂` are arbitrary. -/
theorem cor_verify_d_info_51r (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.sc b ω) ^ 2)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hKt : Tendsto K atTop atTop)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKt
  obtain ⟨Q, Sf, τ, ε₀, hpb⟩ := P.quPbInputs_concrete hd hγd hslow hdiff hgrad hbl hgr hx hK₂ hK hfill
  obtain ⟨c, hc, hlow⟩ := Part1Partials.quorders_lower hpb
  obtain ⟨C, hC, hbes⟩ := P.Iθ_diag_le_Jm (by omega) hDb hx hxD
  have hbes' : ∀ᶠ n in atTop, ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a :=
    (hKt.eventually_ge_atTop 1).mono fun n hn => hbes n hn
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < P.Jm K n a :=
    eventually_all.2 fun a => (P.Jm_tendsto hKt hγd a).eventually_gt_atTop 0
  set M := P.model K x hx Θ Dset O trE2 kl₁ kl₂
  have hΓl : GammaLink M := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a) := fun _ _ => rfl
  have h := Part1Partials.quorders_assInfo (I := M.I) (J := M.Jm) hc hC hJpos hlow hbes'
  refine ⟨⟨c, hc, h.mono fun n hn => hn.1⟩, ⟨c / C, by positivity, ?_⟩, trivial⟩
  filter_upwards [h] with n hn u
  rw [hΓl n, show M.Δ n = fun a => 1 / √(M.I n a a) from funext (hΔ n)]
  exact hn.2 u

end P1ScoreFamily

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

/-- **`cor:verify`(d), known smoothness, `ass:info`, on the model of `cor_verify_d_paper`**, from exactly the
paper's hypotheses for that claim (`supp/part1.tex` l.257-258, `prop:quorders` last sentence):
* `ass:ellip`, `ass:score`(a)/`ass:scorebounds`: `P : P1ScoreLocal'` (fields);
* `ass:nlnondeg` (`supp/part2.tex` l.95-97): `hγd` (`γ_a ≤ d/2`), `hslow` (`ass:tr-density`(ii) for `f₀`),
  `hdiff, hgrad` (`|∇s_a| ≤ C(1+|ω|)^{-γ_a-1}`), `hbl`, `hgr`;
* the first part of `ass:quasi`: `hK₂`, `hfill`; the design: `hx`, `hKt`, `hDb`, `hxD`.
No `ass:nlglobal`, no `C²`, no `H`. `R, hR, Θ, hΘc, hΘcv, hΘU, hΘ` only name the model (the `retΘ` extension `Pe`
of `cor_verify_d_paper`), any `Dset`/`O`/atoms are allowed. -/
theorem cor_verify_d_info_paper_51r (hd : 1 ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    InfoAss (P1ScoreFamily.model (Pe) K x hx Θ Dset O trE2 kl₁ kl₂) := by
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  obtain ⟨εm, hεm, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU hθ0
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
  have hγd' : ∀ a, 2 * (Pe).γ a ≤ d := hγd
  have hsc : ∀ a, (Pe).sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (ret_sc_q P Dr hR a)
  have hℓ0 : (Pe).ℓ (Pe).θ0 (Pe).η0 = P.ℓ P.θ0 P.η0 := funext (P.ret_ℓ_eq Dr hR (hΘW hθ0))
  have hslow' : SlowVar fun ω : E => Real.exp ((Pe).ℓ (Pe).θ0 (Pe).η0 ω) := by rw [hℓ0]; exact hslow
  have hdiff' : ∀ b, Differentiable ℝ ((Pe).sc b) := fun b => by rw [hsc]; exact hdiff b
  have hgrad' : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ ((Pe).sc b) ω‖ ≤ Cg * wR ((Pe).γ b + 1) ω := by
    obtain ⟨Cg, h⟩ := hgrad; exact ⟨Cg, fun b ω => by rw [hsc]; exact h b ω⟩
  have hbl' : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * (Pe).γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (Pe).sc b ω ^ 2 := by
    obtain ⟨cb, hcb, h⟩ := hbl; exact ⟨cb, hcb, h.mono fun K' hK' b => by rw [hsc]; exact hK' b⟩
  have hgr' : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), (Pe).sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * (Pe).sc b ω) ^ 2 := by
    obtain ⟨lam, hlam, h⟩ := hgr
    exact ⟨lam, hlam, h.mono fun K' hK' v => by simp only [hsc]; exact hK' v⟩
  exact (Pe).cor_verify_d_info_51r hd hγd' hslow' hdiff' hgrad' hbl' hgr' hx hKt hDb hxD hK₂ hfill
    Θ Dset O trE2 kl₁ kl₂

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(d), quasi-uniform designs, smoothness known, each claim from its own paper hypotheses**
(`supp/part1.tex` l.257-260, l.245):
* `ass:info` (`InfoAss`) from `ass:ellip`, `ass:scorebounds` (fields of `P`), `ass:nlnondeg` (`hγd`, `hslow`,
  `hdiff`, `hgrad`, `hbl`, `hgr`) and the first part of `ass:quasi` (`hK₂`, `hfill`) only
  (`cor_verify_d_info_paper_51r`);
* `ass:ident` (`IdentAss`) and the ML clauses of `thm:main1`(b) when in addition `C²` (`hC2`, `ass:score`(a)),
  `ass:nlglobal` (`hLd, hLb, hSd, hSb, hglob`; `prop:quident`), `Kₙ ≥ 1`, and `H` of `ass:ident`
  (`H ⊆ H' ∩ B(η₀,R)` compact convex, `η₀ ∈ H`, nonempty interior, `η* ∈ H`) hold (`cor_verify_d_paper`). -/
theorem cor_verify_d_paper_51r (hd : 1 ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] :
    let M := P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldO (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    InfoAss M ∧
    ∀ (_hC2 : P.ScoreC2) (_hK1 : ∀ n, 1 ≤ K n)
      (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (_hAL : 0 ≤ AL)
      (_hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
      (_hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * wR 1 ω)
      (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
      (_hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
      (_hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 → ‖Sω θ a ω‖ ≤ AL * (wR (P.γ a) ω * wR 1 ω))
      (_hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
        c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR (P.γ a) ω ^ 2) - C ≤
          ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
      {H : Set N} (_hH : H ⊆ P.H') (_hHR : H ⊆ Metric.ball P.η0 R) (_hHc : IsCompact H) (_hHv : Convex ℝ H)
      (_hη₀ : P.η0 ∈ H) (_hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (_hηs : ηs ∈ H),
      IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
      (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
        ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
          (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 D ((Pe).Qf η)) ∧
            MLEJets.FieldRegular Lc H ∧
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
            MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  intro M
  refine ⟨P.cor_verify_d_info_paper_51r hR hΘc hΘcv hΘU hΘ hd hx hKt hDb hxD hK₂ hfill hγd hslow hdiff hgrad
    hbl hgr D _ _ _ _, ?_⟩
  intro hC2 hK1 Lω AL hAL hLd hLb Sω hSd hSb hglob H hH hHR hHc hHv hη₀ hint ηs hηs
  exact (P.cor_verify_d_paper hR hΘc hΘcv hΘU hΘ hd hC2 hx hK1 hKt hDb hxD hK₂ hfill hγd hdiff hgrad hbl hgr
    Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs).2

end Main

end P1ScoreLocal'

end MLEJets.Bridge
