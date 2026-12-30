import MLEJets.Bridge.ComposePart3FarLanD
import MLEJets.Bridge.P3LanS
import MLEJets.Bridge.P3CentEnvSys

/-!
# `thm:globalmle` on the concrete centred grid model: the `P3Grid`, its atoms, the K and near links

Paper: `supp/part3.tex`, `ass:K` (global conditions with unknown smoothness), `lem:pc-near`, `thm:globalmle`;
main text `thm:grid` ("main1 applies" with the smoothness unknown).

The composition `P3_thm_globalmle_lan_d` (`ComposePart3FarLanD`) works on an abstract `P3Model` with a `P3Grid`.
Here the grid is built for the concrete model of a `P3FoldModelN` (the centred model `centModel` of `sec:unknown`):

* `P3FoldModelN.fuN`, `symN`: the density `f_{ϑ₀+Δₙu}` and the folded symbols `s_a = (∂_af)_h/f_h` at `u`;
* `P3FoldModelN.gridN`: the `P3Grid` of the concrete model, Whittle information `J_h(u)_{ab} = (c_D/2)∫_{C_h}s_as_b`,
  `idInt n u = ∫_{C_h}r_u²`, the other atoms supplied as propositions; `kLink_gridN`: `P3GridKLink` (by definition);
* for the centred model (`cgM`, the norming `Δ_h = diag(J_h)^{-1/2}` of `thm:lanS`), the atoms read as the paper's
  statements (`centGrid`): `AssAB` = Assumptions E–F at `ϑ₀`, `AssABunif` = `ass:K`(i) (`centAssKi`), `AssC1` =
  Assumption G (first part), `envSys` = the envelope system of `app:unknown`, `symb` = `|s_a| ≤ CM^h_a` on `C_h`,
  `bandK` = `ass:K`(ii) (`centBandK`, with the infimum over the level `a`), `AssKiii` = `ass:K`(iii) (`centKiii`),
  `AssH`, `AssH2` false (no nuisance: only the branch `H = {η₀}` of the global verification is available);
* `centU Θ`: the image of the raw parameter set `Θ` in centred local coordinates `u = Δ_h⁻¹(ϑᶜ-ϑᶜ₀)`;
* **`centGrid_nearLink`**: `P3GridNearLink` for `centU Θ`, `iβ = β`, `Lₙ = log(1/hₙ)`: `Δ ≥ 0`, `L > 0` eventually,
  `Δ_{ββ}L → 0` (from Assumptions F, G and the setting), and `ass:K`(iii) gives Assumption D on the near sets;
* **`centRawNear`**: the named input `P3RawNear` (`Θ` bounded in centred coordinates on the near region,
  `|τᶜ - τᶜ₀| ≤ |τ - τ₀| + 2|β-β₀|L`), derived.

Hypothesis on `Θ` kept besides the paper's: `Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` (`hΘ`), the domain `Θ'ₙ` on which
`centModel` is the paper's model (outside it `centModel` is clipped to `ϑ₀`). 

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### The grid of a `P3FoldModelN` -/

namespace P3FoldModelN

variable {q r : ℕ} (M : P3FoldModelN q r d)

/-- `f_{ϑ₀+Δₙu}` (the density read at the local coordinate `u`, inside `Θ'ₙ`). -/
def fuN (n : ℕ) (u : P3Vec q) : (Fin d → ℝ) → ℝ := M.fθ n (M.ptS n u)

/-- The folded symbol `s_a = (∂_af)_h / f_h` at `ϑ₀ + Δₙu`. -/
def symN (n : ℕ) (u : P3Vec q) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (M.h n) (M.dθ n (M.ptS n u) a) ω / foldSum (M.h n) (M.fuN n u) ω

/-- **The grid of the concrete model of `M`**: `J_h(u)_{ab} = (c_D/2)∫_{C_h}s_as_b`, `idInt n u = ∫_{C_h}r_u²`; the
other atoms are supplied. -/
def gridN (A : P3Atoms q r M.toFoldCov.toCovData.N) (cD : ℝ) (AssAB : P3Vec r → Prop)
    (AssABunif AssC1 envSys symb : Prop) (AssH : Set (P3Vec r) → Prop) (AssH2 bandK AssKiii : Prop) :
    P3Grid (M.toFoldCov.toCovData.toModel A) where
  Jw n u _ := Matrix.of fun a b => cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.symN n u a ω * M.symN n u b ω
  AssAB := AssAB
  AssABunif := AssABunif
  AssC1 := AssC1
  envSys := envSys
  symb := symb
  idInt n u := p3RInt M.h M.fuN n u
  AssH := AssH
  AssH2 := AssH2
  bandK := bandK
  AssKiii := AssKiii

/-- **`P3GridKLink` for `gridN`** (`idInt = ∫_{C_h}r_u²` with `fu = fuN`). -/
theorem kLink_gridN (A : P3Atoms q r M.toFoldCov.toCovData.N) (cD : ℝ) (AssAB : P3Vec r → Prop)
    (AssABunif AssC1 envSys symb : Prop) (AssH : Set (P3Vec r) → Prop) (AssH2 bandK AssKiii : Prop) :
    P3GridKLink (M.gridN A cD AssAB AssABunif AssC1 envSys symb AssH AssH2 bandK AssKiii) M.h M.fuN :=
  ⟨fun _ _ => rfl⟩

end P3FoldModelN

/-! ### The paper's atoms for the centred model -/

section Atoms

variable {p : ℕ}

/-- **`ass:K`(i)** on `Θ' = U` (evenness and continuity at every point of `U` are part of Assumption E, and
Assumption F(i)–(ii) on `U` is Assumption F): the smoothness is `≥ β₋ > d/2` on `U`; `c(1+|ω|)^{-2β} ≤ f_ϑ ≤
C(1+|ω|)^{-2β}` with `β` the smoothness of `ϑ ∈ U`; Assumption F(iii) at every `ϑ ∈ U`, with constants not
depending on `ϑ`. -/
def centAssKi (L : Jet p → (Fin d → ℝ) → ℝ) (U : Set (Jet p)) (γ : Fin p → ℝ) : Prop :=
  (∃ βm : ℝ, (d : ℝ) / 2 < βm ∧ ∀ x ∈ U, βm ≤ x.2.2) ∧
  (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ U, ∀ ω, c * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) ≤ Real.exp (L x ω) ∧
    Real.exp (L x ω) ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2)) ∧
  (∀ x ∈ U, ContDiff ℝ 1 (L x) ∧ ContDiff ℝ 1 (Partials19b.pd L x Partials19b.eTau) ∧ (∀ j, ContDiff ℝ 1 (Partials19b.pd L x (Partials19b.eTh j))) ∧
    ContDiff ℝ 1 (Partials19b.pd L x Partials19b.eBe)) ∧
  (∃ C : ℝ, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L x) ω ≤ C * Partials19b.wEnv 1 ω ∧
    (∀ j, Partials19b.gradNorm (Partials19b.pd L x (Partials19b.eTh j)) ω ≤ C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv 1 ω)) ∧
    Partials19b.gradNorm (fun ω => Partials19b.pd L x Partials19b.eBe ω + Real.log (1 + Partials19b.nsq ω)) ω ≤ C * Partials19b.wEnv 1 ω)

/-- **`ass:K`(ii)** (separation on the band `B_h = {π/(4h) ≤ |ω| ≤ π/(2h)}`): for all small `h` and `ϑ ∈ Θ` with
`|β-β₀| ≥ 1/log(1/h)`, `inf_a h^d∫_{B_h}min{(log(f_{ϑ,h}/f_{ϑ₀,h}) - a)², 1} ≥ c min{(β-β₀)², 1}`. -/
def centBandK (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (Θ : Set (Jet p)) (h : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Θ, 1 / Real.log (1 / h n) ≤ |x.2.2 - x₀.2.2| →
    c * min ((x.2.2 - x₀.2.2) ^ 2) 1 ≤ ⨅ a : ℝ, h n ^ d * ∫ ω in (GaussianLean.closedAnnulus (π / (4 * h n))
      (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))), min ((GaussianLean.TaperGrid.logRatioFold (h n) (fun ξ => Real.exp (L x ξ))
        (fun ξ => Real.exp (L x₀ ξ)) ω - a) ^ 2) 1

/-- **`ass:K`(iii)** (identifiability near the truth), in centred coordinates `v = ϑᶜ` (`ϑ = A_hϑᶜ ∈ Θ`): for every
`C₀ ≥ 1` there are `c, C₁ > 0` with `∫_{C_h}(f_{ϑ,h}/f_{ϑ₀,h} - 1)² ≥ c|Δ_h⁻¹(ϑᶜ-ϑᶜ₀)|² - C₁` for `ϑ ∈ Θ`,
`|β-β₀| ≤ C₀/log(1/h)`. -/
def centKiii (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (Θ : Set (Jet p)) (h : ℕ → ℝ)
    (Δ : ℕ → Fin (p + 2) → ℝ) : Prop :=
  ∀ C0 : ℝ, 1 ≤ C0 → ∃ c C1 : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec (p + 2), cent x₀.2.2 (h n) v ∈ Θ →
    |(jetOf v).2.2 - x₀.2.2| ≤ C0 / Real.log (1 / h n) →
    c * ‖(WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ n a : P3Vec (p + 2))‖ ^ 2 - C1 ≤
      ∫ ω in gridCube (d := d) (h n) 0, (foldSum (h n) (fun ξ => Real.exp (L (cent x₀.2.2 (h n) v) ξ)) ω /
        foldSum (h n) (fun ξ => Real.exp (L x₀ ξ)) ω - 1) ^ 2

/-- The image of the raw parameter set `Θ` in centred local coordinates `u = Δ_h⁻¹(ϑᶜ - ϑᶜ₀)`. -/
def centU (x₀ : Jet p) (Θ : Set (Jet p)) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) : Set (P3Vec (p + 2)) :=
  {u | cent x₀.2.2 (h n) (ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b)) ∈ Θ}

/-- The index of the smoothness coordinate `β`. -/
abbrev iBeta (p : ℕ) : Fin (p + 2) := Fin.succ (Fin.last p)

lemma ofJet_beta (x : Jet p) : ofJet x (iBeta p) = x.2.2 := by simp [ofJet, iBeta]

lemma ofJet_tau (x : Jet p) : ofJet x 0 = x.1 := by simp [ofJet]

lemma ofJet_theta (x : Jet p) (j : Fin p) : ofJet x (Fin.succ (Fin.castSucc j)) = x.2.1 j := by simp [ofJet]

lemma cent_beta (β₀ h : ℝ) (v : P3Vec (p + 2)) : (cent β₀ h v).2.2 = v (iBeta p) := rfl

lemma cent_theta (β₀ h : ℝ) (v : P3Vec (p + 2)) (j : Fin p) : (cent β₀ h v).2.1 j = v (Fin.succ (Fin.castSucc j)) :=
  rfl

lemma cent_tau (β₀ h : ℝ) (v : P3Vec (p + 2)) :
    (cent β₀ h v).1 = v 0 + 2 * (v (iBeta p) - β₀) * Real.log (1 / h) := rfl


/-! ### (P) for the images of `Θ ⊂ Θ'` in centred local coordinates -/

/-- The centred parameter at the local coordinate `u`, read in raw coordinates: `A_h(ϑᶜ₀ + Δu)`. -/
def centMap (x₀ : Jet p) (hn : ℝ) (Δ : Fin (p + 2) → ℝ) (u : P3Vec (p + 2)) : Jet p :=
  cent x₀.2.2 hn (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b))

lemma centMap_zero (x₀ : Jet p) (hn : ℝ) (Δ : Fin (p + 2) → ℝ) : centMap x₀ hn Δ 0 = x₀ := by
  unfold centMap
  have : (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (0 : P3Vec (p + 2)) b) : P3Vec (p + 2)) = ofJet x₀ := by
    ext b; simp
  rw [this, cent_ofJet]

/-- `centMap` is affine. -/
lemma centMap_affine (x₀ : Jet p) (hn : ℝ) (Δ : Fin (p + 2) → ℝ) (x y : P3Vec (p + 2)) (t : ℝ) :
    centMap x₀ hn Δ (x + t • (y - x)) = centMap x₀ hn Δ x + t • (centMap x₀ hn Δ y - centMap x₀ hn Δ x) := by
  set w : P3Vec (p + 2) := WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (y - x) b)
  have hpt : ∀ s : ℝ, (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (x + s • (y - x)) b) : P3Vec (p + 2)) =
      (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp x b)) + s • w := fun s => by
    ext b; simp [w]; ring
  have h1 : centMap x₀ hn Δ y = centMap x₀ hn Δ x + centLin hn w := by
    have := hpt 1
    rw [one_smul, add_sub_cancel] at this
    unfold centMap; rw [this, cent_add_smul, one_smul]
  unfold centMap at h1 ⊢
  rw [hpt t, cent_add_smul, h1, add_sub_cancel_left]

/-- **Displacement of `centMap`**: if `|w_a| ≤ s` for all `a`, `A_h(ϑᶜ₀+Δ(u+w))` and `A_h(ϑᶜ₀+Δu)` are within
`(∑_aΔ_a + 2Δ_βlog(1/h))s` (`τ` moves by `Δ_τw_τ + 2Δ_βw_βlog(1/h)`). -/
lemma centMap_dist_le (x₀ : Jet p) {hn : ℝ} (hL : 0 ≤ Real.log (1 / hn)) {Δ : Fin (p + 2) → ℝ}
    (hΔ : ∀ a, 0 ≤ Δ a) (u w : P3Vec (p + 2)) {s : ℝ} (hw : ∀ a, |w a| ≤ s) :
    dist (centMap x₀ hn Δ (u + w)) (centMap x₀ hn Δ u) ≤
      (∑ a, Δ a + 2 * Δ (iBeta p) * Real.log (1 / hn)) * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (hw 0)
  have hsum : ∀ a, Δ a ≤ ∑ b, Δ b := fun a =>
    Finset.single_le_sum (f := Δ) (fun b _ => hΔ b) (Finset.mem_univ a)
  have hK : ∀ a, Δ a * s ≤ (∑ b, Δ b + 2 * Δ (iBeta p) * Real.log (1 / hn)) * s := fun a => by
    have : 0 ≤ 2 * Δ (iBeta p) * Real.log (1 / hn) := by have := hΔ (iBeta p); positivity
    exact mul_le_mul_of_nonneg_right (by linarith [hsum a]) hs
  have hc : ∀ a, |Δ a * w a| ≤ Δ a * s := fun a => by
    rw [abs_mul, abs_of_nonneg (hΔ a)]; exact mul_le_mul_of_nonneg_left (hw a) (hΔ a)
  have hK0 : 0 ≤ (∑ b, Δ b + 2 * Δ (iBeta p) * Real.log (1 / hn)) * s := (mul_nonneg (hΔ 0) hs).trans (hK 0)
  unfold centMap
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Real.dist_eq, cent_tau, cent_tau]
    have e : (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (u + w) b) : P3Vec (p + 2)) 0 +
        2 * ((ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (u + w) b) : P3Vec (p + 2)) (iBeta p) - x₀.2.2) *
          Real.log (1 / hn) -
        ((ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b) : P3Vec (p + 2)) 0 +
        2 * ((ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b) : P3Vec (p + 2)) (iBeta p) - x₀.2.2) *
          Real.log (1 / hn)) = Δ 0 * w 0 + 2 * (Δ (iBeta p) * w (iBeta p)) * Real.log (1 / hn) := by
      simp; ring
    rw [e]
    have hβ := hc (iBeta p)
    have h2 : |2 * (Δ (iBeta p) * w (iBeta p)) * Real.log (1 / hn)| ≤ 2 * (Δ (iBeta p) * s) * Real.log (1 / hn) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num)) hL
    have h0 := hc 0
    have hsum' : Δ 0 + Δ (iBeta p) ≤ ∑ b, Δ b := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := Δ) (Finset.subset_univ {0, iBeta p})
        (fun b _ _ => hΔ b)
      rwa [Finset.sum_pair (by simp [iBeta, Fin.ext_iff])] at this
    calc _ ≤ |Δ 0 * w 0| + |2 * (Δ (iBeta p) * w (iBeta p)) * Real.log (1 / hn)| := abs_add_le _ _
      _ ≤ Δ 0 * s + 2 * (Δ (iBeta p) * s) * Real.log (1 / hn) := add_le_add h0 h2
      _ ≤ _ := by nlinarith [hΔ (iBeta p)]
  · refine (dist_pi_le_iff hK0).2 fun j => ?_
    rw [Real.dist_eq, cent_theta, cent_theta]
    have e : (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (u + w) b) : P3Vec (p + 2))
        (Fin.succ (Fin.castSucc j)) - (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b) : P3Vec (p + 2))
        (Fin.succ (Fin.castSucc j)) = Δ (Fin.succ (Fin.castSucc j)) * w (Fin.succ (Fin.castSucc j)) := by
      simp; ring
    rw [e]; exact (hc _).trans (hK _)
  · rw [Real.dist_eq, cent_beta, cent_beta]
    have e : (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp (u + w) b) : P3Vec (p + 2)) (iBeta p) -
        (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b) : P3Vec (p + 2)) (iBeta p) =
          Δ (iBeta p) * w (iBeta p) := by
      simp; ring
    rw [e]; exact (hc _).trans (hK _)

lemma centU_eq (x₀ : Jet p) (Θ : Set (Jet p)) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) :
    centU x₀ Θ h Δ n = centMap x₀ (h n) (Δ n) ⁻¹' Θ := rfl

lemma convex_centU {x₀ : Jet p} {Θ : Set (Jet p)} (hΘ : Convex ℝ Θ) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ)
    (n : ℕ) : Convex ℝ (centU x₀ Θ h Δ n) := by
  intro x hx y hy a b ha hb hab
  have e : a • x + b • y = x + b • (y - x) := by
    rw [show a = 1 - b by linarith]; module
  rw [centU_eq, Set.mem_preimage, e, centMap_affine]
  have e2 : centMap x₀ (h n) (Δ n) x + b • (centMap x₀ (h n) (Δ n) y - centMap x₀ (h n) (Δ n) x) =
      a • centMap x₀ (h n) (Δ n) x + b • centMap x₀ (h n) (Δ n) y := by
    rw [show a = 1 - b by linarith]; module
  rw [e2]
  exact hΘ hx hy ha hb hab

end Atoms

/-! ### The centred model and its grid -/

section Cent

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- The centred model of `sec:unknown` with the norming `Δ_h = diag(J_h)^{-1/2}` of `thm:lanS`. -/
abbrev cgM : P3FoldModelN (p + 2) r d :=
  centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm

/-- **The grid of the centred model with the paper's atoms** (`ass:K` on the raw parameter set `Θ`). -/
abbrev centGrid (Θ : Set (Jet p))
    (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :=
  (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).gridN A ((volume (closure Dd)).toReal / (2 * π) ^ d)
    (fun _ => AssE L x₀ U ∧ AssF L x₀ U γ) (centAssKi L U γ)
    (∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => centDelta Dd L x₀ h n a) (max 1 ((d : ℝ) / 2)))
    (∃ C, ∀ n a, ∀ ω ∈ gridCube (d := d) (h n) 0, |centSym L x₀ (h n) a ω| ≤ C * centEnv γ (h n) a ω)
    (fun _ => False) False (centBandK L x₀ Θ h) (centKiii L x₀ Θ h (centDelta Dd L x₀ h))

variable (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

lemma cgM_pt (n : ℕ) (u : P3Vec (p + 2)) :
    (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n u =
      ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) := rfl

/-- On `Θ ⊆ Θ'ₙ`, the density at `u ∈ centU Θ` is `exp L(A_h(ϑᶜ₀ + Δu))`. -/
lemma cgM_fuN_of_mem (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) {n : ℕ}
    {u : P3Vec (p + 2)} (hu : u ∈ centU x₀ Θ h (centDelta Dd L x₀ h) n) :
    (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).fuN n u =
      fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ +
        WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b))) ξ) := by
  have hmem : (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n u ∈
      (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).Θ' n := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hu
    exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  unfold P3FoldModelN.fuN P3FoldModelN.ptS
  rw [ite_eq_left hmem]
  rfl

lemma cgM_fuN_zero (n : ℕ) :
    (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).fuN n 0 = fun ξ => Real.exp (L x₀ ξ) := by
  unfold P3FoldModelN.fuN
  rw [P3FoldModelN.ptS_zero]
  funext ξ
  show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ξ) = _
  rw [cent_ofJet]

/-- **`P3GridNearLink` for the centred model** (`lem:pc-near`, the scales and `ass:K`(iii)): `Δ ≥ 0`,
`log(1/h) > 0` eventually, `Δ_{ββ}log(1/h) → 0`, and `ass:K`(iii) gives Assumption D on the near sets of `centU Θ`. -/
theorem centGrid_nearLink (hd : 1 ≤ d) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (htend : Tendsto h atTop (𝓝 0))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    P3GridNearLink (centGrid hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ A) (iBeta p)
      (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) where
  Δ_nonneg n a := (hΔ n a).le
  Lh_pos := by
    filter_upwards [htend.eventually (gt_mem_nhds one_pos)] with n hn
    exact Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  scale := by
    have hΔp := hΔ
    have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
    obtain ⟨CG, hCG⟩ := hG
    have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔp hcD (fun n a => rfl) hCG
    have := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔp n a).le) hES
    refine this.congr fun n => ?_
    show _ = |centDelta Dd L x₀ h n (iBeta p)| * _
    rw [abs_of_pos (hΔp n _)]
  Kiii hK C0 hC0 := by
    obtain ⟨c, C1, hc, hev⟩ := hK C0 hC0
    refine ⟨c, C1, hc, ?_⟩
    filter_upwards [hev] with n hn u hu
    obtain ⟨hu, hβ⟩ := hu
    set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) with hv
    have hΔp := hΔ n
    have hvb : ∀ b, v b - ofJet x₀ b = centDelta Dd L x₀ h n b * u b := fun b => by
      simp [hv]
    have hβ' : |(jetOf v).2.2 - x₀.2.2| ≤ C0 / Real.log (1 / h n) := by
      have e : (jetOf v).2.2 - x₀.2.2 = centDelta Dd L x₀ h n (iBeta p) * u (iBeta p) := by
        rw [← hvb, ofJet_beta]; rfl
      rw [e]; exact hβ
    have hcent : cent x₀.2.2 (h n) v ∈ Θ := hu
    have key := hn v hcent hβ'
    have hu' : (WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / centDelta Dd L x₀ h n a : P3Vec (p + 2)) = u := by
      ext b
      simp only [PiLp.toLp_apply]
      rw [hvb, mul_div_cancel_left₀ _ (hΔp b).ne']
    rw [hu'] at key
    show c * ‖u‖ ^ 2 - C1 ≤ p3RInt _ _ n u
    unfold p3RInt
    rw [cgM_fuN_of_mem hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ hΘ hu,
      cgM_fuN_zero hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ]
    exact key

/-- **The named input `P3RawNear` for the centred model, derived** (`lem:pc-near`, folding hypothesis): on the near
region, `|Δ_{aa}u_a| ≤ 1 + 2C₀` for `a ≠ β`, since `Θ ⊆ B(ϑ₀,1)` and
`τᶜ - τᶜ₀ = (τ - τ₀) - 2(β-β₀)log(1/h)`, `|β-β₀| < C₀/log(1/h)`. -/
theorem centRawNear (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    P3RawNear ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) := by
  intro C0 hC0
  refine ⟨1 + 2 * C0, Eventually.of_forall fun n u hu a ha => ?_⟩
  obtain ⟨hu, hβ⟩ := hu
  set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) with hv
  have hvb : ∀ b, centDelta Dd L x₀ h n b * u b = v b - ofJet x₀ b := fun b => by simp [hv]
  have hd1 := abs_sub_lt_of_dist (hΘ _ hu).1.2
  obtain ⟨h1, h2, -⟩ := hd1
  show |centDelta Dd L x₀ h n a * u a| ≤ _
  rw [hvb]
  have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  -- `|β - β₀| log(1/h) ≤ C₀`
  have hβL : |v (iBeta p) - x₀.2.2| * Real.log (1 / h n) ≤ C0 := by
    have e : v (iBeta p) - x₀.2.2 = centDelta Dd L x₀ h n (iBeta p) * u (iBeta p) := by
      rw [hvb, ofJet_beta]
    rw [e]
    rcases hL.lt_or_eq with hLp | hL0
    · have hβ0 : |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < C0 / Real.log (1 / h n) := hβ
      exact ((lt_div_iff₀ hLp).1 hβ0).le
    · rw [← hL0, mul_zero]; linarith
  revert ha
  refine Fin.cases ?_ (fun b => ?_) a
  · intro _
    rw [ofJet_tau]
    have e := cent_tau x₀.2.2 (h n) v
    have hτ : v 0 - x₀.1 = ((cent x₀.2.2 (h n) v).1 - x₀.1) - 2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n) := by
      rw [e]; ring
    rw [hτ]
    have ht : |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| ≤ 2 * C0 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hL]; linarith
    calc _ ≤ |(cent x₀.2.2 (h n) v).1 - x₀.1| + |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| := abs_sub _ _
      _ ≤ 1 + 2 * C0 := by linarith
  · refine Fin.lastCases (motive := fun b => Fin.succ b ≠ iBeta p →
      |v (Fin.succ b) - ofJet x₀ (Fin.succ b)| ≤ 1 + 2 * C0) (fun hne => absurd rfl hne) (fun j _ => ?_) b
    rw [ofJet_theta]
    have e := cent_theta x₀.2.2 (h n) v j
    rw [← e]
    linarith [h2 j, show (0 : ℝ) ≤ C0 by linarith]


section Setting

variable (hd : 1 ≤ d) (hDd0 : 0 < (volume (closure Dd)).toReal)
  (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
  (htend : Tendsto h atTop (𝓝 0))

include hF hh hh1 hΔ hd hDd0 hG htend in
/-- `∑_aΔ_a + 2Δ_βlog(1/h) → 0` (Assumptions F, G and the setting). -/
lemma centK_tendsto :
    Tendsto (fun n => ∑ a, centDelta Dd L x₀ h n a + 2 * centDelta Dd L x₀ h n (iBeta p) * Real.log (1 / h n))
      atTop (𝓝 0) := by
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨CG, hCG⟩ := hG
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG
  have h1 : Tendsto (fun n => ∑ a, centDelta Dd L x₀ h n a) atTop (𝓝 0) := by
    have hc : Continuous fun v : Fin (p + 2) → ℝ => ∑ a, v a := by fun_prop
    have := (hc.tendsto 0).comp (tendsto_pi_nhds.2 fun a => centDelta_tendsto_zero (fun n a => (hΔ n a).le) hES a)
    simpa [Function.comp_def] using this
  have h2 := (centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES).const_mul 2
  have := h1.add h2
  rw [mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  first | ring | (simp only [Pi.add_apply]; ring) | (dsimp only; ring)

include hF hh hh1 hΔ hd hDd0 hG htend in
lemma centU_ball {S : Set (Jet p)} (hS : S ∈ 𝓝 x₀) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec (p + 2)) T ⊆ centU x₀ S h (centDelta Dd L x₀ h) n := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hK := (centK_tendsto hF h hh hh1 hΔ hd hDd0 hG htend).mul_const (max T 0)
  rw [zero_mul] at hK
  filter_upwards [hK.eventually (gt_mem_nhds hρ)] with n hn u hu
  have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have hw : ∀ a, |u a| ≤ max T 0 := fun a => by
    have := PiLp.norm_apply_le u a
    rw [Real.norm_eq_abs] at this
    exact this.trans ((mem_closedBall_zero_iff.1 hu).trans (le_max_left _ _))
  have hd' := centMap_dist_le x₀ hL (fun a => (hΔ n a).le) 0 u hw
  rw [zero_add, centMap_zero] at hd'
  rw [centU_eq, Set.mem_preimage]
  exact hball (Metric.mem_ball.2 (hd'.trans_lt hn))

include hF hh hh1 hΔ hd hDd0 hG htend in
/-- **(P) for the centred model** (`lem:pc-near`, (P), before the near cut): with `Θ` compact, a neighbourhood of
`ϑ₀`, inside the open convex `Θ'`, the images `Uₙ`, `𝒰ₙ` of `Θ`, `Θ'` in centred local coordinates satisfy (P)
(`H = H₁ = {η₀}`): `𝒰ₙ` convex, both contain every ball for small `h` (`Δ → 0`, `Δ_βlog(1/h) → 0`), and
`Uₙ⁺ ⊆ 𝒰ₙ` (a unit cube moves `A_h(ϑᶜ₀+Δu)` by at most `∑Δ + 2Δ_βlog(1/h) → 0`). -/
theorem centHypP {Θ Θ' : Set (Jet p)} (hΘc : IsCompact Θ) (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ')
    (hsub : Θ ⊆ Θ') (hx : Θ ∈ 𝓝 x₀) :
    ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).HypP
      (centU x₀ Θ' h (centDelta Dd L x₀ h)) (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} {η0} where
  calU_convex n := convex_centU hΘ'v h _ n
  calU_ball T := centU_ball hF h hh hh1 hΔ hd hDd0 hG htend (Filter.mem_of_superset hx hsub) T
  U_ball T := centU_ball hF h hh hh1 hΔ hd hDd0 hG htend hx T
  U_cubes := by
    obtain ⟨δ, hδ, hth⟩ := hΘc.exists_cthickening_subset_open hΘ'o hsub
    have hK := centK_tendsto hF h hh hh1 hΔ hd hDd0 hG htend
    filter_upwards [hK.eventually (gt_mem_nhds hδ)] with n hn x hx'
    obtain ⟨k, ⟨y, hy, hyk⟩, hxk⟩ := hx'
    have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
    have hw : ∀ a, |(x - y) a| ≤ 1 := fun a => by
      have e : (x - y) a = x a - y a := rfl
      rw [e, abs_sub_le_iff]
      constructor <;> linarith [(hyk a).1, (hyk a).2, (hxk a).1, (hxk a).2]
    have hd' := centMap_dist_le x₀ hL (fun a => (hΔ n a).le) y (x - y) hw
    rw [add_sub_cancel, mul_one] at hd'
    rw [centU_eq, Set.mem_preimage]
    exact hth (Metric.mem_cthickening_of_dist_le _ _ δ Θ hy (hd'.trans hn.le))
  H_compact := isCompact_singleton
  H_convex := convex_singleton _
  η0_mem := rfl
  H1_sub := subset_rfl
  H1_closed := isClosed_singleton
  H1_ne := Set.singleton_nonempty _

/-- **`P3IsCovModel`** for the concrete centred model (reuse of `isCovModel_toModel`). -/
theorem cgM_isCovModel :
    P3IsCovModel ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (fun n u => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig n u η0)
      (fun n a => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.dSig n η0 a)
      (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig
      (fun n η a => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Δ n a •
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.dSig n η a) :=
  (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.isCovModel_toModel A

end Setting

end Cent

end MLEJets.Bridge
