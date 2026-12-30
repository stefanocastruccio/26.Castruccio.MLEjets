import MLEJets.Bridge.NlBetaFarHBlock_54b
import MLEJets.Bridge.NlBetaFarBlocks_53h

/-!
# `cor:far`(c) over `Θ × H` for a general `NlBetaFamily` — `P2FarBlocksCev` from (FR2)

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) (the rates `ρ = e^{dL}n^{-1}L^{-κ₃}`, `δ ≤ C'ρ log n`,
`δ' ≤ C_δρ log n`, `2#𝒦 ≥ c e^{dL}L^{-(κ₁+2)d}`, `log 𝒩 = O(log n)`), on the far part `{|β − β₀| ≥ 2/Lₙ} × H` of the
raw parameter set `Θ × S × H` (as `affK_blocksEv_H_53a` for the affine example).

The raw coordinates (jet, noise, nuisance) are bounded uniformly in `n` (`H` compact), the bracket constant
`C₄ = (q+1+r)(C+2)/2` is fixed, and the cover count is `(4R/ρ+2)^{q+1+r}`, so `log 𝒩 ≤ 5(q+1+r) log n`.

* `AfGH_54b` (the far set in raw form);
* **`NlBetaAssH2_53o.blocksEvH_54b`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The far set in raw form, nuisance in `H`**: `θ₂ ∈ H`, raw jet values in `Θ`, noise variance in `S`,
`2/Lₙ ≤ |Δₙ_βθ_β|`. -/
def AfGH_54b (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (Θ : Set (Fin q → ℝ)) (S : Set ℝ)
    (H : Set (P2Vec r)) (n : ℕ) : Set ((Fin (q + 1) → ℝ) × P2Vec r) :=
  {θ | θ.2 ∈ H ∧ Fin.init (P.rawG_53h L Δ σ0sq n θ.1) ∈ Θ ∧ P.rawG_53h L Δ σ0sq n θ.1 (Fin.last q) ∈ S ∧
    2 / L n ≤ |Δ n (Fin.castSucc P.iβ) * θ.1 (Fin.castSucc P.iβ)|}

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

set_option maxHeartbeats 4000000 in
/-- **`P2FarBlocksCev` for the general family on the far part of `Θ × S × H`** (the copy of `blocksEv_53h`; `η`-cells), from (FR2) at the
centres along the sequence (`GenFR2H_54b` with the rates of `cor:far`(c)). `S ⊆ [s₋, s₊]`, `s₋ > 0`. -/
theorem NlBetaAssH2_53o.blocksEvH_54b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} {slo shi : ℝ} (hslo : 0 < slo) (hS : ∀ s ∈ S, slo ≤ s ∧ s ≤ shi)
    (far : ℕ → Set (P2Vec (q + 1) × P2Vec r))
    (hfar : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ P.AfGH_54b L Δ σ0sq Θ S H n)
    (hneF : ∀ᶠ n in atTop, (P.AfGH_54b L Δ σ0sq Θ S H n).Nonempty)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (sp : ℕ → ℝ) {Csp : ℝ} (hCsp : 0 < Csp) (hsp : ∀ᶠ n in atTop, 0 < sp n ∧ sp n ≤ Csp * L n)
    (Hs : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike Hs u)
    (hFR2 : ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        P.GenFR2H_54b L K xd Δ hΔ σ0sq hσ n
          ((fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawH_54b L Δ σ0sq n θ) '' P.AfGH_54b L Δ σ0sq Θ S H n)
          (C4H_54b q r C * rhoG_53h d L K ((κ₁ + 2) * d + 4) n) (rhoG_53h d L K ((κ₁ + 2) * d + 4) n) (sp n)
          (affKf L κ₁ n) Hs wr cN ε ε') :
    P2FarBlocksCev (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss far (Fin (q + 1 + r) → ℤ) (Fin d → ℤ) L d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hC := h.base.C_nonneg_52m
  have hc := h.base.c_pos
  obtain ⟨C₀s, cs, c', Cs, Ks, hC₀s, hcs, hc', hCs, HB⟩ := h.blockDataH_54b hd
  obtain ⟨Cε, η, hCε, hη, hev⟩ := hFR2
  obtain ⟨RΘ, hRΘ0, hRΘ⟩ := h.base.exists_bound_53h
  obtain ⟨RH, hRH⟩ := h.base.Hcpt.isBounded.subset_closedBall 0
  have hRH0 : ∀ e ∈ H, ‖e‖ ≤ max RH 0 := fun e he => by
    have := hRH he
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  -- constants
  have hβlo : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  set R : ℝ := RΘ + |shi| + max RH 0 with hRdef
  have hR0 : 0 ≤ R := by positivity
  set κ₃ : ℝ := (κ₁ + 2) * d + 4
  have hκ₃0 : 0 ≤ κ₃ := by positivity
  set s : ℝ := (d + 2 * βlo) / 2
  have hs : (d : ℝ) < s := by simp only [s]; linarith
  set g : ℝ := 2 * βlo - s
  have hg : 0 < g := by simp only [g, s]; linarith
  set C4 : ℝ := C4H_54b q r C
  have hC40 : 0 ≤ C4 := C4H_nonneg_54b hC
  set C₂ : ℝ := 4 / (s - d)
  have hC₂ : 0 ≤ C₂ := div_nonneg (by norm_num) (by linarith)
  have hexp : 2 + 2 ≤ C₂ * (s - d) := by
    simp only [C₂]; rw [div_mul_cancel₀ _ (by linarith : s - d ≠ 0)]; norm_num
  set C'n : ℝ := 8 * C4 * (C₂ + 1) + 8 / slo
  have hC' : 8 * C4 * (C₂ + 1) ≤ C'n := le_add_of_nonneg_right (by positivity)
  have hC'σ : 8 ≤ C'n * slo := by
    have : C'n * slo = 8 * C4 * (C₂ + 1) * slo + 8 := by simp only [C'n]; field_simp
    rw [this]; have : 0 ≤ 8 * C4 * (C₂ + 1) * slo := by positivity
    linarith
  have hC'σ0 : 0 < C'n * slo := by linarith
  set c₀ : ℝ := 2 * c' * c
  set cm : ℝ := cs / Csp ^ d
  set CN : ℝ := ((q + 1 + r : ℕ) : ℝ) * (3 + 2)
  have hCN : 0 ≤ CN := by positivity
  set vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol : 0 ≤ vol := measureReal_nonneg
  set Kc : ℝ := max (C * Real.exp 1 * d * vol / (s - d) / 2) 1
  have hKc : 0 < Kc := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M1 : ℝ := max (max (C₀s * Csp) (4 * √d * Csp)) 1
  have hM1 : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M2 : ℝ := Cs * (1 + 8 * C) * Csp / c + 1
  have hM2 : 0 < M2 := by have : 0 ≤ Cs * (1 + 8 * C) * Csp / c := by positivity
                          linarith
  set Mc : ℝ := 2 * R + 1
  have hMc : 0 < Mc := by positivity
  set m1 : ℝ := min 1 (min (g / (C4 + 1)) (min (slo / 2) (1 / (C4 + 1))))
  have hm1 : 0 < m1 := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- eventual facts in `x = Lₙ`
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have X0 := hLt.eventually (eventually_ge_atTop (max 2 Ks))
  have X1 := hLt.eventually (ev_rpow_exp_le (-κ₃) (2 * P.β0 - d) m1 (by linarith [P.dim_lt]) hm1)
  have X2 := hLt.eventually (ev_rpow_exp_le κ₃ (2 * P.β0 + d) 1 (by linarith) one_pos)
  have X3 := hLt.eventually (ev_rpow_exp_le 0 (2 * P.β0) (1 / Kc) (by linarith) (by positivity))
  have X4 := hLt.eventually (ev_rpow_exp_le (1 + κ₁) 1 (1 / M1) one_pos (by positivity))
  have X5 := hLt.eventually (ev_rpow_exp_le (3 + κ₁) 1 (1 / M2) one_pos (by positivity))
  have X6 := hLt.eventually (ev_rpow_exp_le 1 (2 * P.β0) (1 / Mc) (by linarith) (by positivity))
  have X7 := hLt.eventually (ev_rpow_exp_le κ₁ (1 / 2) 1 (by norm_num) one_pos)
  refine ⟨c₀, P.AfGH_54b L Δ σ0sq Θ S H, κ₁, κ₃, η, cm, C'n, 3 * C4, Cε, CN, by positivity, by positivity,
    by positivity, by positivity, hCε, hCN, hη, hκ₁, by simp only [κ₃]; linarith, hfar, ?_⟩
  filter_upwards [hev, hsp, affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 3, X0, X1, X2, X3, X4, X5, X6, X7, hneF]
    with n hFn hspn hKn hK3 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hne
  obtain ⟨wr, cN, ε, ε', hcN, h0, h0', hε, hrate, hF⟩ := hFn
  set x := L n with hxdef
  have hx2' : 2 ≤ x := (le_max_left _ _).trans hx0
  have hxKs : Ks ≤ x := (le_max_right _ _).trans hx0
  have hx1' : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hn3 : (3 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK3
  have hKpos : (0 : ℝ) < K n := by linarith
  set ρ : ℝ := rhoG_53h d L K κ₃ n with hρdef
  have hρr : ρ = x ^ (-κ₃) * Real.exp (-(2 * P.β0 - d) * x) := by
    rw [hρdef, rhoG_53h, hKn]; exact exp_div_exp_rpow d (2 * P.β0) κ₃ x
  have hρpos : 0 < ρ := by rw [hρr]; exact mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.exp_pos _)
  rw [← hρr] at hx1
  have hρ1' : ρ ≤ 1 := hx1.trans (min_le_left _ _)
  have hC41 : 0 < C4 + 1 := by linarith
  have hρg : ρ ≤ g / (C4 + 1) := hx1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρσ : ρ ≤ slo / 2 := hx1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρC : ρ ≤ 1 / (C4 + 1) := hx1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ1 : C4 * ρ ≤ 1 := by
    rw [le_div_iff₀ hC41] at hρC; nlinarith
  have hρs : C4 * ρ ≤ 2 * βlo - s := by
    rw [le_div_iff₀ hC41] at hρg; show C4 * ρ ≤ g; nlinarith
  have hρn : (K n : ℝ) ^ (-(2 : ℝ)) ≤ ρ := by
    rw [hKn, ← Real.exp_mul, hρr]
    have e2 : Real.exp (-(2 * P.β0 + d) * x) * Real.exp (-(2 * P.β0 - d) * x) = Real.exp (2 * P.β0 * x * -2) := by
      rw [← Real.exp_add]; ring_nf
    have e1 : x ^ κ₃ * x ^ (-κ₃) = 1 := by
      rw [← Real.rpow_add hxpos]; simp
    calc Real.exp (2 * P.β0 * x * -2) = (x ^ κ₃ * Real.exp (-(2 * P.β0 + d) * x)) *
          (x ^ (-κ₃) * Real.exp (-(2 * P.β0 - d) * x)) := by
          rw [← e2]; rw [show x ^ κ₃ * Real.exp (-(2 * P.β0 + d) * x) *
            (x ^ (-κ₃) * Real.exp (-(2 * P.β0 - d) * x)) = (x ^ κ₃ * x ^ (-κ₃)) *
            (Real.exp (-(2 * P.β0 + d) * x) * Real.exp (-(2 * P.β0 - d) * x)) by ring, e1, one_mul]
      _ ≤ 1 * (x ^ (-κ₃) * Real.exp (-(2 * P.β0 - d) * x)) :=
          mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ = _ := one_mul _
  have hnK : 4 * (C * Real.exp 1 * d * vol / (s - d)) / (C'n * slo) ≤ (K n : ℝ) := by
    rw [div_le_iff₀ hC'σ0]
    rw [Real.rpow_zero, one_mul] at hx3
    have hKc' : Kc ≤ Real.exp (2 * P.β0 * x) := by
      have h1 : Kc * Real.exp (-(2 * P.β0) * x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx3 hKc.le
        rwa [mul_one_div_cancel hKc.ne'] at this
      have e : Kc = Kc * Real.exp (-(2 * P.β0) * x) * Real.exp (2 * P.β0 * x) := by
        rw [mul_assoc Kc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
      rw [e]
      calc Kc * Real.exp (-(2 * P.β0) * x) * Real.exp (2 * P.β0 * x) ≤ 1 * Real.exp (2 * P.β0 * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := one_mul _
    have hT : C * Real.exp 1 * d * vol / (s - d) / 2 ≤ Kc := le_max_left _ _
    have hsd : 0 < s - d := by linarith
    have hT0' : 0 ≤ C * Real.exp 1 * d * vol / (s - d) := by positivity
    rw [hKn]
    have h8 : 8 * Real.exp (2 * P.β0 * x) ≤ Real.exp (2 * P.β0 * x) * (C'n * slo) := by
      have := mul_le_mul_of_nonneg_left hC'σ (Real.exp_pos (2 * P.β0 * x)).le
      linarith
    nlinarith
  -- (FR3) choices
  set Kf : ℝ := affKf L κ₁ n
  have hKfe : Kf = Real.exp x * x ^ (-κ₁) := rfl
  have hK4 : M1 * x ≤ Kf := by
    have := le_exp_rpow_of hxpos hM1 (j := 1) hx4
    rwa [Real.rpow_one] at this
  have hK5 : M2 * x ^ 3 ≤ Kf := by
    have := le_exp_rpow_of hxpos hM2 (j := 3) hx5
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hM1a : C₀s * Csp ≤ M1 := (le_max_left _ _).trans (le_max_left _ _)
  have hM1b : 4 * √d * Csp ≤ M1 := (le_max_right _ _).trans (le_max_left _ _)
  have hM1c : 1 ≤ M1 := le_max_right _ _
  have hKx : x ≤ Kf := by nlinarith
  have hKf1 : 1 ≤ Kf := hx1'.trans hKx
  have hKfs : Ks ≤ Kf := hxKs.trans hKx
  have hsp0 := hspn.1
  have hspx := hspn.2
  have hspK : sp n ≤ Kf / C₀s := by
    rw [le_div_iff₀ hC₀s]
    have : sp n * C₀s ≤ Csp * x * C₀s := mul_le_mul_of_nonneg_right hspx hC₀s.le
    nlinarith
  have hspd : √d * sp n ≤ Kf / 4 := by
    have h1 : √d * sp n ≤ √d * (Csp * x) := mul_le_mul_of_nonneg_left hspx (Real.sqrt_nonneg _)
    have h2 : 4 * √d * Csp * x ≤ M1 * x := mul_le_mul_of_nonneg_right hM1b hxpos.le
    linarith
  have hKfn : Kf ≤ (K n : ℝ) := by
    rw [hKfe, hKn]
    have h1 : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1' (neg_nonpos.2 hκ₁)
    have h2 : Real.exp x ≤ Real.exp (2 * P.β0 * x) := Real.exp_le_exp.2 (by nlinarith [P.dim_lt])
    calc Real.exp x * x ^ (-κ₁) ≤ Real.exp x * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h2
  -- `1/log K^f ≤ 2/x`: `K^f ≥ e^{x/2}`
  have hbβK : 1 / Real.log Kf ≤ 2 / x := by
    have hKf2 : Real.exp (x / 2) ≤ Kf := by
      rw [hKfe]
      have h1 : x ^ κ₁ ≤ Real.exp (x / 2) := by
        have e : Real.exp (-(1 / 2) * x) * Real.exp (x / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
        have := mul_le_mul_of_nonneg_right hx7 (Real.exp_pos (x / 2)).le
        rw [mul_assoc, e, mul_one, one_mul] at this
        exact this
      rw [Real.rpow_neg hxpos.le]
      have hk : 0 < x ^ κ₁ := Real.rpow_pos_of_pos hxpos _
      rw [← div_eq_mul_inv, le_div_iff₀ hk]
      have : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (x / 2)]
    have hl : x / 2 ≤ Real.log Kf := by
      have := Real.log_le_log (Real.exp_pos _) hKf2
      rwa [Real.log_exp] at this
    rw [div_le_div_iff₀ (show (0:ℝ) < Real.log Kf by linarith) hxpos]
    linarith
  have hc₀ : c₀ / x ^ 2 ≤ c' * (c * min ((2 / x) ^ 2) 1 - Cs * (sp n / Kf + 8 * C / Kf * sp n)) := by
    have hmin : min ((2 / x) ^ 2) 1 = 4 / x ^ 2 := by
      rw [div_pow, show (2:ℝ) ^ 2 = 4 by norm_num]
      refine min_eq_left ?_
      rw [div_le_one (show (0:ℝ) < x ^ 2 by positivity)]
      nlinarith
    rw [hmin]
    have hKf0 : 0 < Kf := by linarith
    have hrem : Cs * (sp n / Kf + 8 * C / Kf * sp n) ≤ 2 * c / x ^ 2 := by
      have e : Cs * (sp n / Kf + 8 * C / Kf * sp n) = Cs * (1 + 8 * C) * sp n / Kf := by field_simp
      rw [e, div_le_div_iff₀ hKf0 (by positivity)]
      have hA : 0 ≤ Cs * (1 + 8 * C) := by positivity
      have h1 : Cs * (1 + 8 * C) * sp n ≤ Cs * (1 + 8 * C) * (Csp * x) := mul_le_mul_of_nonneg_left hspx hA
      have hM2' : Cs * (1 + 8 * C) * Csp ≤ M2 * c := by
        simp only [M2]; rw [add_mul, div_mul_cancel₀ _ hc.ne']; linarith
      have h3 : 2 * c * (M2 * x ^ 3) ≤ 2 * c * Kf := mul_le_mul_of_nonneg_left hK5 (by positivity)
      have hx3' : 0 ≤ x ^ 3 := by positivity
      have h4 : Cs * (1 + 8 * C) * Csp * x ^ 3 ≤ M2 * c * x ^ 3 := mul_le_mul_of_nonneg_right hM2' hx3'
      calc Cs * (1 + 8 * C) * sp n * x ^ 2 ≤ Cs * (1 + 8 * C) * (Csp * x) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Cs * (1 + 8 * C) * Csp * x ^ 3 := by ring
        _ ≤ M2 * c * x ^ 3 := h4
        _ ≤ 2 * c * (M2 * x ^ 3) := by nlinarith [mul_nonneg hM2.le hc.le]
        _ ≤ _ := h3
    have e2 : c₀ / x ^ 2 = c' * (c * (4 / x ^ 2) - 2 * c / x ^ 2) := by
      simp only [c₀]; field_simp; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    linarith
  -- the far set: raw bounds
  have hΘ : ∀ θ ∈ P.AfGH_54b L Δ σ0sq Θ S H n, θ.2 ∈ H ∧ Fin.init (P.rawG_53h L Δ σ0sq n θ.1) ∈ Θ ∧
      ∀ i, |P.rawH_54b L Δ σ0sq n θ i| ≤ R := fun θ hθ => by
    have hRHn : 0 ≤ max RH 0 := le_max_right _ _
    refine ⟨hθ.1, hθ.2.1, fun i => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      have e0 : P.rawH_54b L Δ σ0sq n θ (Fin.castAdd r i) = P.rawG_53h L Δ σ0sq n θ.1 i := by
        simp only [rawH_54b, Fin.append_left]
      rw [e0]
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨h1, h2⟩ := hS _ hθ.2.2.1
        rw [abs_of_pos (by linarith)]
        have := le_abs_self shi
        simp only [hRdef]; linarith
      | cast i =>
        have := hRΘ _ hθ.2.1 i
        have e : Fin.init (P.rawG_53h L Δ σ0sq n θ.1) i = P.rawG_53h L Δ σ0sq n θ.1 (Fin.castSucc i) := rfl
        rw [← e]
        have := abs_nonneg shi
        simp only [hRdef]; linarith
    | right j =>
      have e0 : P.rawH_54b L Δ σ0sq n θ (Fin.natAdd (q + 1) j) = θ.2 j := by
        simp only [rawH_54b, Fin.append_right]
      rw [e0]
      have h1 : |θ.2 j| ≤ ‖θ.2‖ := by
        have := PiLp.norm_apply_le θ.2 j
        rwa [Real.norm_eq_abs] at this
      have h2 := hRH0 _ hθ.1
      have := abs_nonneg shi
      simp only [hRdef]; linarith
  have hσl : ∀ θ ∈ P.AfGH_54b L Δ σ0sq Θ S H n, slo ≤ P.rawG_53h L Δ σ0sq n θ.1 (Fin.last q) :=
    fun θ hθ => (hS _ hθ.2.2.1).1
  have hbβ : ∀ θ ∈ P.AfGH_54b L Δ σ0sq Θ S H n, 2 / x ≤ |Fin.init (P.rawG_53h L Δ σ0sq n θ.1) P.iβ - P.β0| :=
    fun θ hθ => by rw [rawG_beta_53h]; exact hθ.2.2.2
  obtain ⟨Bk, hδ, hδ', hBε, hBε', hBL, hBK, hcard, hcnt⟩ := HB L K xd Δ hΔ σ0sq hσ n (P.AfGH_54b L Δ σ0sq Θ S H n)
    hne hR0 hΘ hσl hρpos hρ1 hρs hs (n' := K n) (C₂ := C₂) (C' := C'n) (Cρ := 2) hn3 rfl hC₂ hslo hρσ hρn
    hC' hC'σ hexp hnK Hs u hH Kf (sp n) hKf1 hKfs hsp0 hspK hspd hKfn (bβ := 2 / x) (by positivity) hbβK hbβ
    (c₀ := c₀) (Lb := L n) hc₀ wr hcN h0 h0' hε hF
  refine ⟨Bk, hBL, ?_, ?_, ?_, ?_, ?_⟩
  · -- counting
    have h1 := count_lower (c := cs) (C := Csp) (κ := κ₁) d hcs.le hCsp hsp0 hspx hx1' hκ₁
    exact h1.trans hcnt
  · -- δ
    rw [hδ]
    show C'n * ρ * Real.log (K n) ≤ C'n * (Real.exp (d * L n) / K n * L n ^ (-κ₃)) * Real.log (K n)
    rfl
  · -- δ'
    rw [hδ']
    show 3 * C4 * ρ * Real.log (K n) ≤ 3 * C4 * (Real.exp (d * L n) / K n * L n ^ (-κ₃)) * Real.log (K n)
    rfl
  · rw [hBε, hBε']; exact hrate
  · -- log 𝒩
    show Real.log (Bk.s.card) ≤ CN * Real.log (K n)
    have hc1 : (1 : ℝ) ≤ Bk.s.card := by exact_mod_cast Bk.hs.card_pos
    have hb : 0 < 4 * R / ρ + 2 := by positivity
    have h1 : Real.log (Bk.s.card) ≤ ((q + 1 + r : ℕ) : ℝ) * Real.log (4 * R / ρ + 2) := by
      have := Real.log_pow (4 * R / ρ + 2) (q + 1 + r)
      rw [← this]; exact Real.log_le_log (by linarith) hcard
    have hMxK : 2 * R ≤ (K n : ℝ) := by
      have hx6' : x * Real.exp (-(2 * P.β0) * x) ≤ 1 / Mc := by simpa [Real.rpow_one] using hx6
      have : Mc * x ≤ Real.exp (2 * P.β0 * x) := by
        have h1 : Mc * (x * Real.exp (-(2 * P.β0) * x)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hx6' hMc.le
          rwa [mul_one_div_cancel hMc.ne'] at this
        have e : Mc * x = Mc * (x * Real.exp (-(2 * P.β0) * x)) * Real.exp (2 * P.β0 * x) := by
          rw [mul_assoc Mc, mul_assoc x, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
        rw [e]
        calc Mc * (x * Real.exp (-(2 * P.β0) * x)) * Real.exp (2 * P.β0 * x) ≤ 1 * Real.exp (2 * P.β0 * x) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = _ := one_mul _
      have : 2 * R ≤ Mc * x := by simp only [Mc]; nlinarith
      rw [hKn]; linarith
    have h2 := MLEJets.NlBetaW.log_cover_le_log_n' (q := q + 1 + r) (R := 2 * R) (a := 2) (by positivity) hMxK
      (by linarith) hρn hρ1'
    rw [show 2 * (2 * R) / ρ = 4 * R / ρ by ring] at h2
    simp only [CN]
    linarith

end NlBetaFamily

end MLEJets.NlBeta
