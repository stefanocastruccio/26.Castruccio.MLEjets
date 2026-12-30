import MLEJets.Bridge.NoisyInfoEpsNd_52v
import MLEJets.Bridge.Part2SharpRep_51m

/-!
# the information at the truth for the paper's family `P1ScoreLocal'` (review C, defect B1)

`prop:nlboundary`, `prop:nlorders` and `prop:nlnoise` concern the Fisher information of the noisy data at the truth
`(ϑ₀,η₀)`. Their Lean versions were stated for a `P1ScoreFamily` (global differentiability, measurability, local
domination, bounded `U`, `H'`: more than `ass:score`(a), which asks for these on `U × H'` only). Here the objects
are defined directly for the paper's family `P : P1ScoreLocal' q (P2Vec r) d` from `log f` and the score at the truth:

* `S0_53x`, `rawDF_53x`, `rawDS_53x`, **`rawInfo_53x`** (`Iₙ,ₐ_b = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, `Σ = Σ[f₀] + σ₀²I`,
  `Σ'ₐ = Σ[∂_{θ_a}ℓ₀ f₀]`, `Σ'ₑ = I`), `jetInfo_53x`, `Jε_53x` (`∫_{|ω|≤N_n}(1+|ω|)^{-2γ_j}`, `N_n = Kₙ^{1/s}`);
* **`NlNondegAt_53x`** (`ass:nlnondeg` at the truth, with slow variation), `JetInfoLower_53x`, `InfoEpsJet_53x` and
  **`InfoEps_53x`** (all three clauses of `ass:infoeps`: jet diagonal, `I_{n,εε} ≥ cn`, eigenvalues of `Γₙ`).

For any extension `Q = D.extend R hR` of `P` (retraction data `D`, `R > 0`; `Q` equals `P` near the truth,
`RetData.ℓe_eq`, `Dℓe_eq`), these are the `P1ScoreFamily` objects of `Q`:

* `ext_ell0_53x`, `ext_Dell0_53x`; **`rawInfo_ext_53x`**, `jetInfo_ext_53x`, `Jε_ext_53x`;
* **`nlNondegAt_ext_53x`**, `jetInfoLower_ext_53x`, `infoEpsJet_ext_53x` (iff);
* `exists_ext_53x`: an extension exists (`Θ = {ϑ₀}`, `R = 1`).

So every statement about the information at the truth proved for a `P1ScoreFamily` transfers to the paper's family
(`PropNl_53x.lean`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower

namespace P1ScoreLocal'

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The information at the truth -/

/-- `Σₙ(0,η₀) = Σ[f₀] + σ₀²I`. -/
def S0_53x (n : ℕ) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) + σ0sq • 1

/-- `∂_{θ_a}ℓ₀ f₀` for a jet coordinate, `0` for the noise. -/
def rawDF_53x (a : Fin (q + 1)) : E → ℝ :=
  if h : a = Fin.last q then 0 else
    fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single (a.castPred h) 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)

/-- `Σ'ₐ = Σ[∂_{θ_a}ℓ₀ f₀]` (jet), `Σ'ₑ = I` (noise). -/
def rawDS_53x (n : ℕ) (a : Fin (q + 1)) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (x n) (P.rawDF_53x a) + (if a = Fin.last q then (1 : ℝ) else 0) • 1

/-- **The Fisher information about `(ϑ, σ_ε²)` of the noisy data at the truth**, for the paper's family:
`Iₙ,ₐ_b = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`. -/
def rawInfo_53x (n : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b =>
    ((P.S0_53x K x σ0sq n)⁻¹ * P.rawDS_53x K x n a * (P.S0_53x K x σ0sq n)⁻¹ * P.rawDS_53x K x n b).trace / 2

/-- The information about the jet (`σ_ε²` known). -/
def jetInfo_53x (n : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun a b => P.rawInfo_53x K x σ0sq n a.castSucc b.castSucc

/-- `J^ε_{n,j} = ∫_{|ω|≤N_n}(1+|ω|)^{-2γ_j}`, `N_n = Kₙ^{1/s}` (`s = 2β`). -/
def Jε_53x (n : ℕ) (j : Fin q) : ℝ :=
  (∫⁻ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ j)))).toReal

/-- **`ass:nlnondeg` at the truth, with "`log f` varies slowly"**, for the paper's family (the predicate
`P1ScoreFamily.NlNondegAt` with `log f₀` and the scores of `P`). -/
def NlNondegAt_53x : Prop :=
  SlowVar (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) ∧
  (∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ∧
  (∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * GaussianLean.R1.wP (P.γ b + 1) ω) ∧
  (∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
    ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2) ∧
  (∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
    lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)

/-- The jet lower bound `vᵀIₙv ≥ c∑v_a²J^ε_{n,a}` on the jet span (`prop:nlorders`). -/
def JetInfoLower_53x : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
    c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε_53x K n j) a : ℝ) ≤
      v ⬝ᵥ (P.rawInfo_53x K x σ0sq n *ᵥ v)

/-- `ass:infoeps`, jet diagonal and eigenvalue clauses (`P1ScoreFamily.InfoEpsJet` for the paper's family). -/
def InfoEpsJet_53x : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
    c * P.Jε_53x K n j ≤ P.rawInfo_53x K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : Fin (q + 1) → ℝ,
    c * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt (P.rawInfo_53x K x σ0sq n a a)) *
      P.rawInfo_53x K x σ0sq n * diagonal (fun a => 1 / Real.sqrt (P.rawInfo_53x K x σ0sq n a a))) *ᵥ u)

/-- **`ass:infoeps`, all three clauses**: `I_{n,aa} ≥ cJ^ε_{n,a}` (jet), `I_{n,εε} ≥ cKₙ`, and the smallest eigenvalue
of `Γₙ = ΔₙIₙΔₙ` (`Δₙ = diag(Iₙ)^{-1/2}`) at least `c`. -/
def InfoEps_53x : Prop :=
  P.InfoEpsJet_53x K x σ0sq ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * ((K n : ℕ) : ℝ) ≤ P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q)

/-! ### Transfer to any extension -/

section Ext

variable (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R)

local notation "Q" => P1ScoreLocal.RetData.extend D R hR

lemma ext_ell0_53x (ω : E) : (Q).ℓ (Q).θ0 (Q).η0 ω = P.ℓ P.θ0 P.η0 ω :=
  D.ℓe_eq R hR D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω

lemma ext_Dell0_53x (ω : E) (b : Fin q) :
    (Q).Dℓ (Q).θ0 (Q).η0 ω (Pi.single b 1) = P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := by
  have h := D.Dℓe_eq R hR D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω
  exact congrArg (fun L : (Fin q → ℝ) →L[ℝ] ℝ => L (Pi.single b 1)) h

lemma ext_γ_53x : (Q).γ = P.γ := rfl

lemma ext_s_53x : (Q).s = P.s := rfl

lemma ext_θ0_53x : (Q).θ0 = P.θ0 := rfl

lemma ext_η0_53x : (Q).η0 = P.η0 := rfl

/-- **The information at the truth of any extension is that of the paper's family.** -/
theorem rawInfo_ext_53x : (Q).rawInfo K x σ0sq = P.rawInfo_53x K x σ0sq := by
  funext n
  have h1 : (fun ω => Real.exp ((Q).ℓ (Q).θ0 (Q).η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    funext fun ω => by rw [ext_ell0_53x P D hR]
  have h2 : (Q).S0 K x σ0sq n = P.S0_53x K x σ0sq n := by
    simp only [P1ScoreFamily.S0, S0_53x, h1]
  have h3 : ∀ a, (Q).rawDF a = P.rawDF_53x a := by
    intro a
    unfold P1ScoreFamily.rawDF rawDF_53x
    split_ifs with h
    · rfl
    · funext ω
      rw [ext_ell0_53x P D hR, ext_Dell0_53x P D hR]
  have h4 : ∀ a, (Q).rawDS K x n a = P.rawDS_53x K x n a := by
    intro a
    simp only [P1ScoreFamily.rawDS, rawDS_53x, h3]
  ext a b
  simp only [P1ScoreFamily.rawInfo, rawInfo_53x, Matrix.of_apply, h2, h4]

theorem jetInfo_ext_53x : (Q).jetInfo K x σ0sq = P.jetInfo_53x K x σ0sq := by
  funext n
  ext a b
  simp only [P1ScoreFamily.jetInfo, jetInfo_53x, rawInfo_ext_53x P K x σ0sq D hR]

theorem Jε_ext_53x : (Q).Jε K = P.Jε_53x K := rfl

/-- **`ass:nlnondeg` at the truth transfers to any extension.** -/
theorem nlNondegAt_ext_53x : (Q).NlNondegAt (Q).η0 ↔ P.NlNondegAt_53x := by
  have e1 : (fun ω => Real.exp ((Q).ℓ (Q).θ0 (Q).η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    funext fun ω => by rw [ext_ell0_53x P D hR]
  have e2 : ∀ b, (fun ω => (Q).Dℓ (Q).θ0 (Q).η0 ω (Pi.single b 1)) = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) :=
    fun b => funext fun ω => ext_Dell0_53x P D hR ω b
  unfold P1ScoreFamily.NlNondegAt NlNondegAt_53x
  simp only [e1, ext_Dell0_53x P D hR, ext_γ_53x P D hR]

theorem jetInfoLower_ext_53x : (Q).JetInfoLower K x σ0sq ↔ P.JetInfoLower_53x K x σ0sq := by
  unfold P1ScoreFamily.JetInfoLower JetInfoLower_53x
  rw [rawInfo_ext_53x P K x σ0sq D hR, Jε_ext_53x P K D hR]

theorem infoEpsJet_ext_53x : (Q).InfoEpsJet K x σ0sq ↔ P.InfoEpsJet_53x K x σ0sq := by
  unfold P1ScoreFamily.InfoEpsJet InfoEpsJet_53x
  rw [rawInfo_ext_53x P K x σ0sq D hR, Jε_ext_53x P K D hR]

end Ext

/-- **An extension exists** (retraction data around `Θ = {ϑ₀}`). -/
theorem exists_ext_53x : Nonempty (P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) := by
  obtain ⟨D, -⟩ := (P1ScoreLocal'.toLocal P).exists_retData isCompact_singleton (convex_singleton _)
    (singleton_subset_iff.2 P.θ0_mem) rfl
  exact ⟨D⟩

end P1ScoreLocal'

end MLEJets.Bridge
