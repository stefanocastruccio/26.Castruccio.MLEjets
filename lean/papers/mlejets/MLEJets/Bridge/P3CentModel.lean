import MLEJets.AssFMVT
import MLEJets.AssFSup
import MLEJets.Bridge.P3FoldCovN

/-!
# `sec:unknown`: the centred model `F^c(·;ϑ^c) = f_{A_hϑ^c}` as a `P3FoldModelN`

Paper: `supp/part3.tex`, Section `sec:unknown` (*Model*, *Centred coordinates*, Assumptions `ass:E`, `ass:F`).

* `expL_le_near`: from Assumption E (upper bound), F(i) and the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)`, by
  `logL_mvt`: `f_ϑ ≤ B(1+|ω|)^{-2β₀+2|β-β₀|}` for `ϑ ∈ U`, `dist(ϑ,ϑ₀) < 1`;
* `abs_pd_le_of_comp`: `|∂_vL| ≤ c(1+pC+C+log(1+|ω|²))` for a direction with entries `|v_·| ≤ c`;
* indexing `Fin (p+2) ↔ Jet p` (`jetOf`, `ofJet`; `0 ↦ τ`, `j+1 ↦ θ_j`, `p+1 ↦ β`), the centring map
  `cent β₀ h ϑ^c = (τ^c + 2(β-β₀)log(1/h), θ, β)` and its linear part `centLin h`;
* `exists_centModel`: the `P3FoldModelN` with `fθ n ϑ^c = exp ∘ L(cent β₀ h_n ϑ^c)`,
  `dθ n ϑ₀^c a = e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀)` (`d f = (dL)e^L`), on
  `Θ' n = cent⁻¹(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}`, `ε₀ = (2β₀-d)/4`, with exponent `s_n = 2β₀ - 2ε₀ > d`
  (the log factor of `∂_β` and of `2log(1/h)` absorbed by `ε₀`).
-/

namespace MLEJets.Partials19b

open Real

variable {p d : ℕ}

lemma log_one_add_nsq_le (ω : Fin d → ℝ) : Real.log (1 + nsq ω) ≤ 2 * Real.log (1 + eNorm ω) := by
  have he := Partials19b.eNorm_nonneg ω
  rw [← Real.log_rpow (by linarith), ← eNorm_sq]
  refine Real.log_le_log (by positivity) ?_
  norm_num; nlinarith

lemma log_one_add_nsq_le_rpow {ε : ℝ} (hε : 0 < ε) (ω : Fin d → ℝ) :
    Real.log (1 + nsq ω) ≤ 2 / ε * (1 + eNorm ω) ^ ε := by
  have he := Partials19b.eNorm_nonneg ω
  have := Real.log_le_rpow_div (x := 1 + eNorm ω) (by linarith) hε
  have h2 := log_one_add_nsq_le ω
  rw [div_mul_eq_mul_div]; linarith [show 2 * ((1 + eNorm ω) ^ ε / ε) = 2 * (1 + eNorm ω) ^ ε / ε by ring]

lemma abs_sub_lt_of_dist {x x₀ : Jet p} (hx : dist x x₀ < 1) :
    |x.1 - x₀.1| < 1 ∧ (∀ j, |x.2.1 j - x₀.2.1 j| < 1) ∧ |x.2.2 - x₀.2.2| < 1 := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by rw [← Real.dist_eq]; exact h1, fun j => ?_, by rw [← Real.dist_eq]; exact h3⟩
  rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ j).trans_lt h2

/-- **The density near the truth**: `f_ϑ ≤ B(1+|ω|)^{-2β₀+2|β-β₀|}` on `U ∩ B(ϑ₀,1)`. -/
theorem expL_le_near {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U, dist x x₀ < 1 → ∀ ω,
      Real.exp (L x ω) ≤ B * (1 + eNorm ω) ^ (-2 * x₀.2.2 + 2 * |x.2.2 - x₀.2.2|) := by
  obtain ⟨C, hC0, hC⟩ := logL_mvt hF hU hUc hx₀ hLS
  obtain ⟨_, C0, _, hC0p, hb⟩ := hE.bounds
  set K := 1 + C * p + C
  refine ⟨C0 * Real.exp K, by positivity, fun x hx hd ω => ?_⟩
  obtain ⟨h1, h2, h3⟩ := abs_sub_lt_of_dist hd
  have he := Partials19b.eNorm_nonneg ω
  set lam := Real.log (1 + eNorm ω)
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hℓ := log_one_add_nsq_le ω
  have hℓ0 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
  have hm := hC x hx ω
  have hsum : C * ∑ j, |x.2.1 j - x₀.2.1 j| ≤ C * p := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc ∑ j, |x.2.1 j - x₀.2.1 j| ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h2 j).le
      _ = p := by simp
  have hβ : C * |x.2.2 - x₀.2.2| ≤ C := by nlinarith [abs_nonneg (x.2.2 - x₀.2.2)]
  have hneg : -((x.2.2 - x₀.2.2) * Real.log (1 + nsq ω)) ≤ |x.2.2 - x₀.2.2| * (2 * lam) := by
    have := neg_abs_le (x.2.2 - x₀.2.2)
    nlinarith [abs_nonneg (x.2.2 - x₀.2.2)]
  have hL : L x ω ≤ L x₀ ω + (2 * |x.2.2 - x₀.2.2|) * lam + K := by
    have := (abs_le.1 hm).2; nlinarith
  have hpow : ∀ y : ℝ, (1 + eNorm ω) ^ y = Real.exp (lam * y) := fun y =>
    Real.rpow_def_of_pos (by linarith) y
  have hx0 : Real.exp (L x₀ ω) ≤ C0 * Real.exp (lam * (-2 * x₀.2.2)) := by rw [← hpow]; exact (hb ω).2
  calc Real.exp (L x ω) ≤ Real.exp (L x₀ ω) * Real.exp ((2 * |x.2.2 - x₀.2.2|) * lam) * Real.exp K := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hL
    _ ≤ C0 * Real.exp (lam * (-2 * x₀.2.2)) * Real.exp ((2 * |x.2.2 - x₀.2.2|) * lam) * Real.exp K := by
        gcongr
    _ = C0 * Real.exp K * (1 + eNorm ω) ^ (-2 * x₀.2.2 + 2 * |x.2.2 - x₀.2.2|) := by
        rw [hpow, show lam * (-2 * x₀.2.2 + 2 * |x.2.2 - x₀.2.2|) =
          lam * (-2 * x₀.2.2) + (2 * |x.2.2 - x₀.2.2|) * lam by ring, Real.exp_add (lam * (-2 * x₀.2.2))]; ring

/-- **First derivatives in a bounded direction** from F(i) and `∂_τL = 1`. -/
theorem abs_pd_le_of_comp {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ (v : Jet p) (c : ℝ), |v.1| ≤ c → (∀ j, |v.2.1 j| ≤ c) → |v.2.2| ≤ c →
      ∀ ω, |pd L x v ω| ≤ c * (1 + p * C + C + Real.log (1 + nsq ω)) := by
  obtain ⟨C, hC⟩ := hF.first
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀ hx₀ 0).2
  refine ⟨C, hC0, fun x hx v c h1 h2 h3 ω => ?_⟩
  have hd : DifferentiableAt ℝ (fun y => L y ω) x :=
    ((hF.smooth ω).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  obtain ⟨hθ, hβ⟩ := hC x hx ω
  have hc : 0 ≤ c := (abs_nonneg _).trans h1
  have hℓ0 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
  rw [pd_eq_comb hd, pd_tau_of_logScale hLS, mul_one]
  have hθ' : ∀ j, |pd L x (eTh j) ω| ≤ C := fun j =>
    (hθ j).trans ((mul_le_mul_of_nonneg_left (wEnv_le_one (hF.order j).1 ω) hC0).trans (by rw [mul_one]))
  have hβ' : |pd L x eBe ω| ≤ C + Real.log (1 + nsq ω) := by
    have := abs_sub_abs_le_abs_sub (pd L x eBe ω) (-Real.log (1 + nsq ω))
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hℓ0] at this; linarith
  have hs : |∑ j, v.2.1 j * pd L x (eTh j) ω| ≤ c * (p * C) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |v.2.1 j * pd L x (eTh j) ω| ≤ ∑ _j : Fin p, c * C := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (h2 j) (hθ' j) (abs_nonneg _) hc
      _ = c * (p * C) := by simp; ring
  have hb : |v.2.2 * pd L x eBe ω| ≤ c * (C + Real.log (1 + nsq ω)) := by
    rw [abs_mul]; exact mul_le_mul h3 hβ' (abs_nonneg _) hc
  calc |v.1 + ∑ j, v.2.1 j * pd L x (eTh j) ω + v.2.2 * pd L x eBe ω|
      ≤ |v.1| + |∑ j, v.2.1 j * pd L x (eTh j) ω| + |v.2.2 * pd L x eBe ω| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ c + c * (p * C) + c * (C + Real.log (1 + nsq ω)) := by gcongr
    _ = _ := by ring

end MLEJets.Partials19b

namespace MLEJets.Bridge

open Real Metric MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

variable {p r d : ℕ}

/-- coordinates `Fin (p+2) → Jet p`: `0 ↦ τ`, `j+1 ↦ θ_j`, `p+1 ↦ β` -/
def jetOf (v : P3Vec (p + 2)) : Jet p :=
  (v 0, fun j => v (Fin.succ (Fin.castSucc j)), v (Fin.succ (Fin.last p)))

/-- the inverse coordinates -/
noncomputable def ofJet (x : Jet p) : P3Vec (p + 2) :=
  WithLp.toLp 2 (Fin.cons x.1 (Fin.snoc x.2.1 x.2.2 : Fin (p + 1) → ℝ))

@[simp] lemma jetOf_ofJet (x : Jet p) : jetOf (ofJet x) = x := by
  obtain ⟨a, b, c⟩ := x
  simp [jetOf, ofJet]

lemma jetOf_add_smul (v w : P3Vec (p + 2)) (t : ℝ) : jetOf (v + t • w) = jetOf v + t • jetOf w := by
  simp only [jetOf]; ext <;> simp

/-- the linear part of the centring map: `(τ^c + 2βlog(1/h), θ, β)` -/
noncomputable def centLin (h : ℝ) (v : P3Vec (p + 2)) : Jet p :=
  ((jetOf v).1 + 2 * (jetOf v).2.2 * Real.log (1 / h), (jetOf v).2.1, (jetOf v).2.2)

/-- the centring map `A_h`: `ϑ^c ↦ (τ^c + 2(β-β₀)log(1/h), θ, β)` -/
noncomputable def cent (β₀ h : ℝ) (v : P3Vec (p + 2)) : Jet p :=
  ((jetOf v).1 + 2 * ((jetOf v).2.2 - β₀) * Real.log (1 / h), (jetOf v).2.1, (jetOf v).2.2)

lemma cent_add_smul (β₀ h : ℝ) (v w : P3Vec (p + 2)) (t : ℝ) :
    cent β₀ h (v + t • w) = cent β₀ h v + t • centLin h w := by
  simp only [cent, centLin, jetOf_add_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp; ring

@[simp] lemma cent_ofJet (x : Jet p) (h : ℝ) : cent x.2.2 h (ofJet x) = x := by
  simp [cent]

lemma continuous_jetOf : Continuous (jetOf (p := p)) := by
  unfold jetOf; fun_prop

lemma continuous_cent (β₀ h : ℝ) : Continuous (cent (p := p) β₀ h) := by
  have := continuous_jetOf (p := p)
  unfold cent
  exact ((continuous_fst.comp this).add (((continuous_snd.comp (continuous_snd.comp this)).sub
    continuous_const).const_mul 2 |>.mul continuous_const)).prodMk
    ((continuous_fst.comp (continuous_snd.comp this)).prodMk (continuous_snd.comp (continuous_snd.comp this)))

/-- `A_he_a` has entries bounded by `1 + 2|log(1/h)|`. -/
lemma centLin_single_bound (h : ℝ) (a : Fin (p + 2)) :
    let w := centLin h (EuclideanSpace.single a (1 : ℝ))
    |w.1| ≤ 1 + 2 * |Real.log (1 / h)| ∧ (∀ j, |w.2.1 j| ≤ 1 + 2 * |Real.log (1 / h)|) ∧
      |w.2.2| ≤ 1 + 2 * |Real.log (1 / h)| := by
  have hs : ∀ i, |(EuclideanSpace.single a (1 : ℝ) : P3Vec (p + 2)) i| ≤ 1 := fun i => by
    rw [PiLp.single_apply]; split_ifs <;> simp
  have hL := abs_nonneg (Real.log (1 / h))
  refine ⟨?_, fun j => ?_, ?_⟩
  · simp only [centLin, jetOf]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [hs 0, hs (Fin.succ (Fin.last p))]
  · simp only [centLin, jetOf]; linarith [hs (Fin.succ (Fin.castSucc j))]
  · simp only [centLin, jetOf]; linarith [hs (Fin.succ (Fin.last p))]

lemma onePlus_rpow_le {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ -s) (ω : Fin d → ℝ) :
    (1 + Partials19b.eNorm ω) ^ t ≤ (1 + ‖ω‖) ^ (-s) := by
  have he := Partials19b.eNorm_nonneg ω
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) ht).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Partials19b.norm_le_eNorm ω]) (by linarith))

/-- `ε₀ = (2β₀-d)/4` -/
noncomputable def cmEps (d : ℕ) (x₀ : Jet p) : ℝ := (2 * x₀.2.2 - d) / 4

/-- `Θ' = A_h^{-1}(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}` -/
def cmTheta (d : ℕ) (x₀ : Jet p) (U : Set (Jet p)) (h : ℝ) : Set (P3Vec (p + 2)) :=
  {v | cent x₀.2.2 h v ∈ U ∩ ball x₀ 1 ∧ |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2}

/-- **The centred model `F^c(·;ϑ^c) = f_{A_hϑ^c}` as a `P3FoldModelN`** (Assumptions E, F(i), the log-scale
structure, on a convex open `U ∋ ϑ₀`; sampling data `N, m, h, Δ` arbitrary). -/
noncomputable def centModel {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) : P3FoldModelN (p + 2) r d where
  N := N
  ϑ0 := ofJet x₀
  η0 := η0
  Δ := Δ
  noise := noise
  h := h
  m := m
  Θ' n := cmTheta d x₀ U (h n)
  fθ n v ω := Real.exp (L (cent x₀.2.2 (h n) v) ω)
  dθ n v a ω := Real.exp (L (cent x₀.2.2 (h n) v) ω) *
    pd L (cent x₀.2.2 (h n) v) (centLin (h n) (EuclideanSpace.single a 1)) ω
  B n := Classical.choose (expL_le_near hE hF hU hUc hx₀ hLS) *
    (1 + (1 + 2 * |Real.log (1 / h n)|) *
      (1 + p * Classical.choose (abs_pd_le_of_comp hF hU hx₀ hLS) +
        Classical.choose (abs_pd_le_of_comp hF hU hx₀ hLS) + 2 / cmEps d x₀))
  s _ := 2 * x₀.2.2 - 2 * cmEps d x₀
  s_gt _ := by have := hE.decay; unfold cmEps; linarith
  isOpen n := ((hU.inter isOpen_ball).preimage (continuous_cent _ _)).inter
    (isOpen_lt (continuous_abs.comp ((continuous_snd.comp (continuous_snd.comp continuous_jetOf)).sub
      continuous_const)) continuous_const)
  mem0 n := by
    have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
    refine ⟨?_, ?_⟩
    · rw [cent_ofJet]; exact ⟨hx₀, mem_ball_self one_pos⟩
    · simp only [jetOf_ofJet, sub_self, abs_zero]; linarith
  pos _ _ _ _ := Real.exp_pos _
  hi n v hv ω := by
    obtain ⟨hB0, hB⟩ := Classical.choose_spec (expL_le_near hE hF hU hUc hx₀ hLS)
    obtain ⟨hC1, -⟩ := Classical.choose_spec (abs_pd_le_of_comp hF hU hx₀ hLS)
    set B0 := Classical.choose (expL_le_near hE hF hU hUc hx₀ hLS)
    set C1 := Classical.choose (abs_pd_le_of_comp hF hU hx₀ hLS)
    have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
    have hv1 := hv.1
    have hδ : |(cent x₀.2.2 (h n) v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hv.2
    have h1 := hB _ hv1.1 hv1.2 ω
    have h2 : (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |(cent x₀.2.2 (h n) v).2.2 - x₀.2.2|) ≤
        (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * cmEps d x₀)) :=
      onePlus_rpow_le (by have := hE.decay; have := Nat.cast_nonneg (α := ℝ) d; unfold cmEps at *; linarith) (by linarith) ω
    have hK : 0 ≤ (1 + 2 * |Real.log (1 / h n)|) * (1 + p * C1 + C1 + 2 / cmEps d x₀) := by positivity
    calc Real.exp (L (cent x₀.2.2 (h n) v) ω) ≤ B0 * (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * cmEps d x₀)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  dhi n v hv a ω := by
    obtain ⟨hB0, hB⟩ := Classical.choose_spec (expL_le_near hE hF hU hUc hx₀ hLS)
    obtain ⟨hC1, hC⟩ := Classical.choose_spec (abs_pd_le_of_comp hF hU hx₀ hLS)
    set B0 := Classical.choose (expL_le_near hE hF hU hUc hx₀ hLS)
    set C1 := Classical.choose (abs_pd_le_of_comp hF hU hx₀ hLS)
    have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
    set ε := cmEps d x₀
    set y := cent x₀.2.2 (h n) v
    set c := 1 + 2 * |Real.log (1 / h n)|
    have hc : 0 ≤ c := by positivity
    have hv1 := hv.1
    have hδ : |y.2.2 - x₀.2.2| < ε / 2 := hv.2
    obtain ⟨hw1, hw2, hw3⟩ := centLin_single_bound (h n) a
    have hpd := hC y hv1.1 _ c hw1 hw2 hw3 ω
    have hen := Partials19b.eNorm_nonneg ω
    have hr1 : 1 ≤ (1 + Partials19b.eNorm ω) ^ ε := Real.one_le_rpow (by linarith) he.le
    have hℓ := log_one_add_nsq_le_rpow he ω
    have hK1 : 0 ≤ 1 + p * C1 + C1 := by positivity
    have hpd' : |pd L y (centLin (h n) (EuclideanSpace.single a 1)) ω| ≤
        c * (1 + p * C1 + C1 + 2 / ε) * (1 + Partials19b.eNorm ω) ^ ε := by
      refine hpd.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      nlinarith
    have h1 := hB y hv1.1 hv1.2 ω
    have h2 : (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) * (1 + Partials19b.eNorm ω) ^ ε ≤
        (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * ε)) := by
      rw [← Real.rpow_add (by linarith)]
      exact onePlus_rpow_le (by have := hE.decay; have := Nat.cast_nonneg (α := ℝ) d; simp only [ε, cmEps] at *; linarith) (by linarith) ω
    have hpos : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) := by positivity
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (L y ω) * |pd L y _ ω|
        ≤ (B0 * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|)) *
            (c * (1 + p * C1 + C1 + 2 / ε) * (1 + Partials19b.eNorm ω) ^ ε) :=
          mul_le_mul h1 hpd' (abs_nonneg _) (by positivity)
      _ = B0 * (c * (1 + p * C1 + C1 + 2 / ε)) *
            ((1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) * (1 + Partials19b.eNorm ω) ^ ε) := by ring
      _ ≤ B0 * (c * (1 + p * C1 + C1 + 2 / ε)) * (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * ε)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB0) (by positivity)
  hdiff n v hv a ω := by
    set y := cent x₀.2.2 (h n) v
    set w := centLin (h n) (EuclideanSpace.single a (1 : ℝ))
    have hy : y ∈ U := hv.1.1
    have hd : DifferentiableAt ℝ (fun z => L z ω) y :=
      ((hF.smooth ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).exp
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, zero_smul, add_zero, pd_eq_fderiv hd]
    · simp only [Function.comp_apply]
      rw [cent_add_smul]
  fθ_meas n v hv := (hE.cont _ hv.1.1).measurable
  dθ_meas n a := by
    show Measurable fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd L (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω
    simp only [cent_ofJet]
    set w := centLin (h n) (EuclideanSpace.single a (1 : ℝ))
    have e : (fun ω => pd L x₀ w ω) = fun ω => w.1 * pd L x₀ eTau ω + ∑ j, w.2.1 j * pd L x₀ (eTh j) ω +
        w.2.2 * pd L x₀ eBe ω := funext fun ω =>
      pd_eq_comb (((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)) w
    obtain ⟨r0, r1, r2, r3⟩ := hF.regular
    have hc : Continuous (fun ω => pd L x₀ w ω) := by
      rw [e]
      exact ((continuous_const.mul r1.continuous).add (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (r2 j).continuous)).add (continuous_const.mul r3.continuous)
    exact ((Real.continuous_exp.comp r0.continuous).mul hc).measurable
  Δ_pos := hΔ
  hh := hh
  hh1 := hh1
  hm := hm

section centModelAPI

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- At `u = 0` the centred folded model is the folded truth `(f_{ϑ₀})_h`. -/
lemma centModel_F_zero (n : ℕ) (η : P3Vec r) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.F n 0 η =
      foldE (h n) (fun ω => Real.exp (L x₀ ω)) := by
  rw [P3FoldModelN.toFoldCov_F_zero]
  show foldE (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω)) = _
  rw [cent_ofJet]

/-- The folded scores: `dF_a = (e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h`. -/
lemma centModel_dF (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.dF n η a =
      foldE (h n) (fun ω => Real.exp (L x₀ ω) *
        pd L x₀ (centLin (h n) (EuclideanSpace.single a 1)) ω) := by
  show foldE (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
    pd L (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) = _
  rw [cent_ofJet]

end centModelAPI

/-- The centred `β`-score: `∂_{A_he_β}L = ∂_βL + 2log(1/h) = κ_h` (using `∂_τL = 1`). -/
lemma pd_centLin_beta {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (h : ℝ) :
    pd L x (centLin h (EuclideanSpace.single (Fin.succ (Fin.last p)) 1)) ω =
      pd L x eBe ω + 2 * Real.log (1 / h) := by
  rw [pd_eq_comb hd, pd_tau_of_logScale hLS]
  simp [centLin, jetOf, PiLp.single_apply, Fin.succ_ne_zero, Fin.succ_inj, Fin.castSucc_ne_last]
  ring

/-- The centred `τ`- and `θ_j`-scores are those of `L`. -/
lemma pd_centLin_tau {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (h : ℝ) :
    pd L x (centLin h (EuclideanSpace.single 0 1)) ω = 1 := by
  rw [pd_eq_comb hd, pd_tau_of_logScale hLS]
  simp [centLin, jetOf, PiLp.single_apply, (Fin.succ_ne_zero _).symm]

lemma pd_centLin_theta {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (h : ℝ)
    (j : Fin p) :
    pd L x (centLin h (EuclideanSpace.single (Fin.succ (Fin.castSucc j)) 1)) ω = pd L x (eTh j) ω := by
  rw [pd_eq_comb hd, pd_tau_of_logScale hLS]
  simp [centLin, jetOf, PiLp.single_apply, Fin.succ_ne_zero, Fin.succ_inj, Fin.castSucc_inj,
    Fin.castSucc_ne_last]

end MLEJets.Bridge
