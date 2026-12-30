import MLEJets.Bridge.P1CorVerifyPeriodicUnifHOut
import MLEJets.Bridge.P1CorVerifyDBessel
import MLEJets.Bridge.P1CorVerifyDWitness

/-!
# `cor:verify`(b), (d): the full `ass:ident` (`IdentAss`), not only (K)

Paper: `supp/part1.tex`, Corollary `cor:verify` (l.245: "Assumptions `ass:info` and `ass:ident` hold"); `ass:ident`
(`supp/notation.tex`; `Skeleton/Part1.lean` `IdentAss`): `Θ × H` with `H` compact, convex, with nonempty interior,
`η₀ ∈ H`, the uniformity clause (`IdentUnif`; for the concrete model `H ⊆ H'`, i.e. `ass:ellip`–`ass:score` on a
neighbourhood of `Θ × H`), and `KL(P_{ϑ,η₀} ‖ P₀) ≥ c|Δₙ⁻¹(ϑ−ϑ₀)|² − C` on `Θ`.

* `P1ScoreFamily.identAss_of_HK`: on the concrete model, (K) of `ass:ident` (`HK`, both divergences) and the
  conditions on `H` give `IdentAss`.
* **`P1ScoreFamily.cor_verify_b_periodic_paper_ident`**: `cor:verify`(b) (periodic designs) with the full
  `IdentAss` for every `H ⊆ H'` compact convex with `η₀ ∈ H` and nonempty interior, on top of the conclusions of
  `cor_verify_b_periodic_full_paper_B2`.
* **`cor_verify_d_bessel_ident`**: the same upgrade for the general (d) theorem `cor_verify_d_bessel` (whose remaining
  named inputs, Construction 3 `QuPbInputs` and step (b) of `prop:quident`, are unchanged).

The conditions on `H` are not derived: in the paper they are part of the statement of `ass:ident` (the set `H` over
which the nuisance is maximised is chosen compact, convex, with nonempty interior); the uniformity clause is
`H ⊆ H'`, where `H'` is the open set on which `ass:score` holds (`P1ScoreFamily` carries it on `U × H'`).

No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson
  MLEJets.Periodic MLEJets.Periodic.PerPattern
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`IdentAss` from (K)** on the concrete Part 1 model: the uniformity clause is `H ⊆ H'`. -/
theorem identAss_of_HK {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} {hx : ∀ n, Function.Injective (x n)}
    {Θ : Set (Fin q → ℝ)} {Dset : Set E} {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}
    {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (hK : HK (P.model K x hx Θ Dset O trE2 kl₁ kl₂).R (P.model K x hx Θ Dset O trE2 kl₁ kl₂).Uθ)
    {H : Set N} (hH : H ⊆ P.H') (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) :
    IdentAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) H := by
  obtain ⟨c, C, hc, hev⟩ := hK
  exact ⟨hH, hHc, hHv, hη₀, hint, c, C, hc, hev.mono fun n hn u hu => (hn u hu).1⟩

/-- **`cor:verify`(b) for periodic designs with the full `ass:ident`** (`supp/part1.tex` l.255-256, proof
l.430-500): the hypotheses of `cor_verify_b_periodic_full_paper_B2` and a nuisance set `H ⊆ H'`, compact, convex,
with `η₀ ∈ H` and nonempty interior; conclusions: `ΔₙIₙΔₙ → Γ` (the normalised Whittle information), `ass:info`, and
`ass:ident` (`IdentAss`). -/
theorem cor_verify_b_periodic_paper_ident [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p)
    (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0)
    (hDi : (interior Dd).Nonempty) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerθ Pat (h n) θ)
    (hθ0 : P.θ0 ∈ Θ) (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    {H : Set N} (hH : H ⊆ P.H') (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    IdentAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) H := by
  obtain ⟨h1, h2, h3⟩ := P.cor_verify_b_periodic_full_paper_B2 hd Pat hD hDb hfr hDi hCB hdf hbf hdg hbg hγd K x hx h
    hh hh1 hh0 r lam hxe hxD hfull hC hΓ hW hΘU Dset O hIDp hθ0 Lω hLd hLdiff
  exact ⟨h1, h2, P.identAss_of_HK h3 hH hHc hHv hη₀ hint⟩

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`cor:verify`(d) with the full `ass:ident`**: `cor_verify_d_bessel` (same hypotheses and named inputs) and a
nuisance set `H ⊆ H'` compact convex with `η₀ ∈ H` and nonempty interior give `ass:info` and `IdentAss`. -/
theorem cor_verify_d_bessel_ident [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}
    (hd : 0 < d) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hΘU : Θ ⊆ P.U) {Db : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded Db)
    (hxD : ∀ n j, x n j ∈ Db)
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (hpb : Part1Partials.QuPbInputs (P.Iθ K x hx) (P.Jm K) Q Sfull SR τ ε₀)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₁ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a - C₁ ≤ P.trG K x hx n u)
    {H : Set N} (hH : H ⊆ P.H') (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) :
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
      IdentAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) H := by
  obtain ⟨h1, h2⟩ := cor_verify_d_bessel P hx hd hKt hγd hΘU hDb hxD hpb hB
  exact ⟨h1, P.identAss_of_HK h2 hH hHc hHv hη₀ hint⟩


/-- **The (d) witness with the full `ass:ident`**: for the smooth family of `cor_verify_d_witness` (`τ` only,
`Θ = B̄(0,1/2)`, the cube design), `ass:info` and `IdentAss` for every `H ⊆ H' = B̄(0,1)` compact convex with
`0 ∈ H` and nonempty interior (e.g. `H = {0}`, the nuisance held at its true value, or `H = B̄(0,1/4)`). -/
theorem cor_verify_d_witness_ident [Nontrivial (EuclideanSpace ℝ (Fin d))] (s γ' : ℝ) (hs : (d : ℝ) < s)
    (hγ' : (d : ℝ) < 2 * γ') (hd : 1 ≤ d) (Dset : Set (EuclideanSpace ℝ (Fin d)))
    (O : Opq (fun n => EuclideanSpace ℝ (Fin ((fun n : ℕ => n) n))) 1 ℝ)
    {H : Set ℝ} (hH : H ⊆ Metric.closedBall 0 1) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : (0 : ℝ) ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) :
    InfoAss ((smFamily s γ' hs hγ').model (fun n => n) (Part1Lower.cubePt d)
        (Part1Lower.cubePt_injective (by omega))
        (closedBall 0 (1 / 2)) Dset O ((smFamily s γ' hs hγ').trG (fun n => n) (Part1Lower.cubePt d)
          (Part1Lower.cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klG (fun n => n) (Part1Lower.cubePt d) (Part1Lower.cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klM' (fun n => n) (Part1Lower.cubePt d) (Part1Lower.cubePt_injective (by omega)))) ∧
      IdentAss ((smFamily s γ' hs hγ').model (fun n => n) (Part1Lower.cubePt d)
        (Part1Lower.cubePt_injective (by omega))
        (closedBall 0 (1 / 2)) Dset O ((smFamily s γ' hs hγ').trG (fun n => n) (Part1Lower.cubePt d)
          (Part1Lower.cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klG (fun n => n) (Part1Lower.cubePt d) (Part1Lower.cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klM' (fun n => n) (Part1Lower.cubePt d) (Part1Lower.cubePt_injective (by omega))))
        H := by
  obtain ⟨h1, h2⟩ := cor_verify_d_witness s γ' hs hγ' hd Dset O
  exact ⟨h1, P1ScoreFamily.identAss_of_HK _ h2 hH hHc hHv hη₀ hint⟩

end MLEJets.Bridge
