import MLEJets.Bridge.FarUMain_58c
import MLEJets.Bridge.FarUSettings_58f

/-!
# `thm:far-U`: unknown smoothness, near and far regions combined

* `FarSet_58c`: the three settings (a)–(c) of `cor:far`, with their number of data `m_n`, design, scale `𝓛_n`, constant `C_min` and rate `κ_n`;
* `FarUHyp_58c`: the setting of `sec:far-U` with (U1) and (U2);
* **`thm_far_U_paper_58c`**: the conclusions (a)–(d), `FarUConcl_58c`.

Dictionary. `ϑ ∈ ℝ^q` (`tjet`; `K.iβ` the smoothness, `K.iτ` the leading coefficient), `η ∈ ℝ^r` (`trem`), `p = Fin.append ϑ η`;
`K.ϑ0 = ϑ₀`, `C.η₀ = η₀`. Centred local coordinates: `phi_58c K n u = ϑ₀ + A_nΔ_nu`, `Δ_n` diagonal and positive, `A_n` the centring shear
`τ = τ^c + sh_n(β-β₀)`; in the paper `sh_n = 2𝓛_n`, here any `|sh_n| ≤ C𝓛_n`. `Σ_p = SigP noise f (x n) p`: covariance of the spectral density `f_p` on
the design, plus the noise variance (a coordinate of `ϑ`), if any. With noise the set `Θ` below is the `Θ × S` of the paper.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Far56c MLEJets.MeanE
open scoped ENNReal

namespace MLEJets.FarU58c

variable {q r d : ℕ}

/-- **The settings of `cor:far`** for the spectral densities `f_p`, `p ∈ P`, truth `p₀`, smoothness coordinate `iβ`: number of data `m`, design `x`,
scale `𝓛`, `C_min`, rate `κ`.
* `grid`: `G_h = hℤ^d ∩ D`, `D` bounded with nonempty interior, along any sequence `h_k → 0+`; no noise; `𝓛 = log(1/h)`, `C_min = 1`,
  `κ = n𝓛^{-2d-2}`; the band condition on grids (`BandGrid`);
* `quasi`: `ass:quasi`, no noise, `𝓛 = d⁻¹log n`, `C_min = 2`, `κ = n𝓛^{-(κ₁+2)d-2}`; the band condition (`BandK`);
* `noisy`: noise variance the coordinate `a`, positive on `P`; `N_n = n^{1/(2β₀)}`, `𝓛 = log N_n`, `C_min = 2`, `κ = N_n^d𝓛^{-(κ₁+2)d-2}`; the fill-distance
  hypothesis or `ass:nlregular` with `2m+2+d > 2(β₊+1)`; the band condition (`BandK`). -/
inductive FarSet_58c {Q : ℕ} (iβ : Fin Q) (noise : Option (Fin Q)) (P : Set (Fin Q → ℝ))
    (f : (Fin Q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (p₀ : Fin Q → ℝ) (βlo βhi : ℝ) :
    (m : ℕ → ℕ) → (∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)) → (ℕ → ℝ) → ℝ → (ℕ → ℝ) → Prop
  | grid (hno : noise = none) (hband : BandGrid iβ P f p₀) {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty) {nn : ℝ → ℕ} {t : ∀ h, Fin (nn h) → EuclideanSpace ℝ (Fin d)}
      (ht : ∀ᶠ h in 𝓝[>] 0, IsGrid D h (t h)) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) :
      FarSet_58c iβ noise P f p₀ βlo βhi (fun k => nn (h k)) (fun k => t (h k)) (fun k => Real.log (1 / h k)) 1
        (fun k => nn (h k) / Real.log (1 / h k) ^ (2 * d + 2))
  | quasi (hno : noise = none) (hband : BandK iβ P f p₀) {D : Set (EuclideanSpace ℝ (Fin d))}
      {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hdes : QuasiDesign D ∅ x) :
      FarSet_58c iβ noise P f p₀ βlo βhi (fun n => n) x (fun n => 1 / d * Real.log n) 2
        (fun n => n * (1 / d * Real.log n) ^ (-((kap1 d βlo + 2) * d) - 2))
  | noisy (a : Fin Q) (hno : noise = some a) (hσ : ∀ p ∈ P, 0 < p a) (hband : BandK iβ P f p₀) {D : Set (EuclideanSpace ℝ (Fin d))}
      {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
      (hdes : FillDesign D ∅ x ∨ ∃ (K₁ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ), IsCompact K₁ ∧
        2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d ∧ NlRegDesign D K₁ (p₀ iβ) m x) :
      FarSet_58c iβ noise P f p₀ βlo βhi (fun n => n) x (fun n => Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ)))) 2
        (fun n => ((n : ℝ) ^ (1 / (2 * p₀ iβ))) ^ d * Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ))) ^ (-((kap1 d βlo + 2) * d) - 2))

/-- **The hypotheses of `thm:far-U`**: the setting of `sec:far-U`, (U1) and (U2). -/
structure FarUHyp_58c {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (C : CovData m q (Fin r → ℝ)) (R : L2Rep q (Fin r → ℝ) m X)
    (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (K : Coord_58c q) (noise : Option (Fin (q + r)))
    (f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    (Θ Θ' : Set (Fin q → ℝ)) (H H₁ : Set (Fin r → ℝ)) (L : ℕ → ℝ) (Cmin C₀ : ℝ) (κ : ℕ → ℝ) (P' : Set (Fin (q + r) → ℝ))
    (βlo βhi c Cb : ℝ) : Prop where
  /-- `Θ` is compact, `ϑ₀ ∈ Θ` (`H` compact, convex, `∋ η₀`, and `H₁ ⊆ H` closed, nonempty, are part of (U1)) -/
  Θc : IsCompact Θ
  mem : K.ϑ0 ∈ Θ
  /-- the centring shear is `O(𝓛_n)` -/
  shear : ∃ Cs : ℝ, ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n
  /-- the covariances of the experiment are `Σ_p`, `p = (ϑ₀ + A_nΔ_nu, η)` -/
  link : Link_58c C K noise f x Θ H
  /-- (U1): all the hypotheses of `sec:lk-hyp`, `U_n` the image of `Θ_near`, `𝒰_n` that of `Θ' ∩ {|β-β₀| < 2C₀/𝓛_n}` -/
  C₀_ge : Cmin ≤ C₀
  U1 : LkFull_57e C R V (near_58c K Θ fun n => C₀ / L n) (near_58c K Θ' fun n => 2 * C₀ / L n) H H₁
  /-- (U2): the bounds of `sec:far-brackets` on an open convex `𝒫' ⊇ Θ × H`, and one of the settings of `cor:far` -/
  c_pos : 0 < c
  C_pos : 0 < Cb
  bounds : FarSetting (Fin.castAdd r K.iβ) noise P' f βlo βhi c Cb
  sub : prodSet_58c Θ H ⊆ P'
  setting : FarSet_58c (Fin.castAdd r K.iβ) noise (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀) βlo βhi m x L Cmin κ

/-- **`thm:far-U` (Unknown smoothness).** Under the setting of `sec:far-U`, (U1) and (U2) (`FarUHyp_58c`), the conclusions (a)–(d)
(`FarUConcl_58c`, whose docstring gives the clauses) hold with the scale, `C_min` and `κ` of the setting of `cor:far`. -/
theorem thm_far_U_paper_58c (hd : 1 ≤ d) {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {C : CovData m q (Fin r → ℝ)}
    {R : L2Rep q (Fin r → ℝ) m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {K : Coord_58c q} {noise : Option (Fin (q + r))}
    {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H₁ : Set (Fin r → ℝ)} {L : ℕ → ℝ} {Cmin C₀ : ℝ} {κ : ℕ → ℝ} {P' : Set (Fin (q + r) → ℝ)}
    {βlo βhi c Cb : ℝ} (h : FarUHyp_58c C R V K noise f x Θ Θ' H H₁ L Cmin C₀ κ P' βlo βhi c Cb) :
    FarUConcl_58c C K noise f x Θ H H₁ L Cmin C₀ κ := by
  have hs := h.U1.all.sets
  have hH : IsCompact H := hs.2.2.2.2.1
  have hη : C.η₀ ∈ H := hs.2.2.2.2.2.2.1
  refine farU_core_58c h.U1 h.C₀_ge ?_ h.link h.Θc h.mem
    (fun n => (continuousOn_SigP h.bounds h.c_pos h.C_pos (x n)).mono h.sub) h.shear
  have hset := h.setting
  have hS := h.bounds
  have hsub := h.sub
  have hΘ := h.Θc
  have h0 := h.mem
  have hc := h.c_pos
  have hC := h.C_pos
  clear h hs
  cases hset with
  | grid hno hband hDb hDi ht hh =>
    subst hno
    exact farBd_a_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband)
      (hDb := hDb) (hDi := hDi) (ht := ht) (hh := hh)
  | quasi hno hband hdes =>
    subst hno
    exact farBd_b_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband) (hdes := hdes)
  | noisy a hno hσ hband hdes =>
    subst hno
    have := farBd_c_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband)
      (hσ := hσ) (hdes := by simpa only [Fin.append_left] using hdes)
    simpa only [Fin.append_left] using this

end MLEJets.FarU58c

#print axioms MLEJets.FarU58c.thm_far_U_paper_58c
