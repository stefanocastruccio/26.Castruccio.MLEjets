import MLEJets.Bridge.RemlAffKJoint_53f
import MLEJets.Bridge.P2CNuisKEqui_52j

/-!
# `cor:reml` clause F: equicontinuity of the contrast `𝒦ₙ` over a compact convex `H` (53j)

* **`R53j.contr_hs2_Ef_sub_le_53j`** (general): `‖E^A(w) − E^A(w')‖²_HS ≤ ‖E(w) − E(w')‖²_HS` for the contrast data
  `AᵀΣA` (the whitened increments compress: `trace_compress_53f`).
* **`affK_contr_KEqui_53j`**: `CovKEqui` of the contrasts of `affCovK` over `H` (`d ≤ 3`): the 52j argument
  (`abs_klPart_sub_le` with the HS Lipschitz bound `affEf_hs2_lip_52j`) for `AᵀΣA`, with the Loewner bracket restricted
  to `range A`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53j

open MeasureTheory Filter Topology Set Matrix MLEJets.Bridge.R52j
open scoped Matrix

/-- **The whitened increments of the contrast data compress**: `‖E^A(u,η) − E^A(v,η')‖²_HS ≤
‖E(u,η) − E(v,η')‖²_HS`. -/
theorem contr_hs2_Ef_sub_le_53j {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : CovData m q N)
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) (n : ℕ)
    (u : Fin q → ℝ) (η : N) (v : Fin q → ℝ) (η' : N) :
    hs2 ((contrCov C A hA).Ef n u η - (contrCov C A hA).Ef n v η') ≤ hs2 (C.Ef n u η - C.Ef n v η') := by
  have e : ∀ {mm : ℕ → ℕ} (D : CovData mm q N) (u : Fin q → ℝ) (η : N) (v : Fin q → ℝ) (η' : N),
      D.Ef n u η - D.Ef n v η' = D.wh n D.η₀ * (D.Sig n u η - D.Sig n v η') * (D.wh n D.η₀)ᵀ := by
    intro mm D u η v η'
    simp only [CovData.Ef, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e, e]
  have hM : (C.Sig n u η - C.Sig n v η')ᵀ = C.Sig n u η - C.Sig n v η' := by
    rw [Matrix.transpose_sub, R53f.sig_symm_53f, R53f.sig_symm_53f]
  have hMA : ((contrCov C A hA).Sig n u η - (contrCov C A hA).Sig n v η')ᵀ =
      (contrCov C A hA).Sig n u η - (contrCov C A hA).Sig n v η' := by
    rw [Matrix.transpose_sub, R53f.sig_symm_53f, R53f.sig_symm_53f]
  rw [← R53f.trace_inv_sq_eq_hs2_53f ((contrCov C A hA).wh_whiten n (contrCov C A hA).η₀) hMA,
    ← R53f.trace_inv_sq_eq_hs2_53f (C.wh_whiten n C.η₀) hM]
  have eA : (contrCov C A hA).Sig n u η - (contrCov C A hA).Sig n v η' =
      (A n)ᵀ * (C.Sig n u η - C.Sig n v η') * A n := by
    show (A n)ᵀ * C.Sig n u η * A n - (A n)ᵀ * C.Sig n v η' * A n = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [eA]
  exact R53f.trace_compress_53f (R53f.sig_symm_53f C n 0 C.η₀) hM (C.wh_whiten n C.η₀)
    ((contrCov C A hA).wh_whiten n C.η₀)

/-- **The Loewner bracket restricts to the contrasts**: `cΣ₀ ≤ Σ ≤ C'Σ₀` gives `cAᵀΣ₀A ≤ AᵀΣA ≤ C'AᵀΣ₀A`. -/
theorem contr_bracket_53j {m k : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) {n : ℕ}
    {u : Fin q → ℝ} {η : N} {c C' : ℝ}
    (h : ∀ x : Fin (m n) → ℝ, c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ C' * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x))) (x : Fin (k n) → ℝ) :
    c * (x ⬝ᵥ ((contrCov C A hA).Sig n 0 (contrCov C A hA).η₀ *ᵥ x)) ≤ x ⬝ᵥ ((contrCov C A hA).Sig n u η *ᵥ x) ∧
      x ⬝ᵥ ((contrCov C A hA).Sig n u η *ᵥ x) ≤ C' * (x ⬝ᵥ ((contrCov C A hA).Sig n 0 (contrCov C A hA).η₀ *ᵥ x)) := by
  show c * (x ⬝ᵥ (((A n)ᵀ * C.Sig n 0 C.η₀ * A n) *ᵥ x)) ≤ x ⬝ᵥ (((A n)ᵀ * C.Sig n u η * A n) *ᵥ x) ∧
    x ⬝ᵥ (((A n)ᵀ * C.Sig n u η * A n) *ᵥ x) ≤ C' * (x ⬝ᵥ (((A n)ᵀ * C.Sig n 0 C.η₀ * A n) *ᵥ x))
  rw [R53f.dot_AtSA_53f, R53f.dot_AtSA_53f]
  exact h (A n *ᵥ x)

end MLEJets.Bridge.R53j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open scoped ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`CovKEqui` of the contrasts over a compact convex `H`** (`d ≤ 3`): `|𝒦ᴬₙ(w) − 𝒦ᴬₙ(w')| ≤ C dist(w,w')`
uniformly on `{‖u‖ ≤ T} × H`. -/
theorem affK_contr_KEqui_53j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) :
    let Cv := contrCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) A hA
    ∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |Cv.klM n z.1 z.2 - Cv.klM n z'.1 z'.2| < t := by
  intro Cv T t ht
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  set T' := |T| with hT'
  have hT'0 : 0 ≤ T' := abs_nonneg T
  have hsubB : Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Metric.closedBall 0 T' :=
    Metric.closedBall_subset_closedBall (le_abs_self T)
  obtain ⟨CL, hCL0, hCLf⟩ := affEf_hs2_lip_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn hHc hHcv hη0 hO hHO hDa hDac T'
  have hCL : ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H,
        hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2) ≤ CL * dist z z' ^ 2 := by
    filter_upwards [hCLf] with n hn z hz z' hz'
    exact (R53j.contr_hs2_Ef_sub_le_53j _ A hA n z.1 z.2 z'.1 z'.2).trans (hn z hz z' hz')
  -- the bracket on the ball
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  set B : Fin (2 + 1) → ℝ := fun _ => 2 with hB
  obtain ⟨c, C', hc, hbrf⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    B halo hah haB
  have hbr : ∀ᶠ n in atTop, ∀ u : Fin (2 + 1) → ℝ, WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      ∀ η ∈ H, ∀ x : Fin (k n) → ℝ,
        c * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ∧
          x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ≤ C' * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) := by
    filter_upwards [hbrf] with n hn u hu η hη x
    exact R53j.contr_bracket_53j _ A hA (hn u hu η hη) x
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have hball : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T', WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ B) n := by
    set T'' := |T'| + 1 with hT''
    have hT''0 : 0 < T'' := by positivity
    have hs1 : ∀ b, ∀ᶠ n in atTop, |Δ n b| * T'' < 2 := fun b =>
      ((hΔ0 b).abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 2 by simp))
    have hs2' : ∀ᶠ n in atTop, |Δ n 1 * L n| * T'' < 4 :=
      (hΔL.abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 4 by simp))
    filter_upwards [eventually_all.2 hs1, hs2', hLpos] with n hn1 hn2 hLn u hu
    have hu1 : ∀ a, |u a| ≤ T'' := fun a => by
      have h1 := norm_le_pi_norm u a
      have h2 : ‖u‖ ≤ T' := mem_closedBall_zero_iff.1 hu
      rw [Real.norm_eq_abs] at h1
      have := le_abs_self T'
      linarith
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| * T'' := fun a => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu1 a) (abs_nonneg _)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2
      linarith [hle a, hn1 a]
    · show |Δ n 1 * u 1| < 4 / L n
      rw [lt_div_iff₀ hLn]
      have h3 : |Δ n 1 * u 1| * L n ≤ |Δ n 1 * L n| * T'' := by
        rw [abs_mul, abs_mul, abs_of_pos hLn]
        have h5 := mul_le_mul_of_nonneg_left (hu1 1) (mul_nonneg (abs_nonneg (Δ n 1)) hLn.le)
        nlinarith [h5]
      linarith
  -- the size of the set
  obtain ⟨R, hR⟩ := hHc.isBounded.exists_norm_le
  set Rd := max T' (R + ‖η0‖) with hRd
  have hRd0 : 0 ≤ Rd := hT'0.trans (le_max_left _ _)
  set S := CL * Rd ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set Kc := 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt CL with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨t / (Kc + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hCL, hbr, hball] with n hCLn hbn hbn' z hz z' hz' hd
  have hzB : z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz.1, hz.2⟩
  have hz'B : z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz'.1, hz'.2⟩
  have h0B : ((0 : Fin (2 + 1) → ℝ), η0) ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H :=
    ⟨Metric.mem_closedBall_self hT'0, hη0⟩
  have hEf0 : Cv.Ef n 0 η0 = 0 := by
    show Cv.wh n Cv.η₀ * Cv.Sig n 0 Cv.η₀ * (Cv.wh n Cv.η₀)ᵀ - 1 = 0
    rw [Cv.wh_whiten, sub_self]
  have hdist0 : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, dist y ((0 : Fin (2 + 1) → ℝ), η0) ≤ Rd :=
    fun y hy => by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [dist_zero_right]; exact (mem_closedBall_zero_iff.1 hy.1).trans (le_max_left _ _)
      · rw [dist_eq_norm]
        have h1 := norm_sub_le y.2 η0
        have h2 := hR _ hy.2
        have h3 : R + ‖η0‖ ≤ Rd := le_max_right _ _
        show ‖y.2 - η0‖ ≤ Rd
        linarith
  have hSz : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, hs2 (Cv.Ef n y.1 y.2) ≤ S := fun y hy => by
    have h := hCLn y hy _ h0B
    rw [show ((0 : Fin (2 + 1) → ℝ), η0).1 = 0 from rfl, show ((0 : Fin (2 + 1) → ℝ), η0).2 = η0 from rfl,
      hEf0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hCL0)
    exact pow_le_pow_left₀ dist_nonneg (hdist0 y hy) 2
  have hherm : ∀ y : (Fin (2 + 1) → ℝ) × P2Vec r, (Cv.Ef n y.1 y.2).IsHermitian := fun y => by
    have h := Cv.St_symm n y.1 y.2
    rw [Cv.St_eq] at h
    have : (Cv.Ef n y.1 y.2)ᵀ = Cv.Ef n y.1 y.2 := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have heig : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, ∀ i, c ≤ 1 + (hherm y).eigenvalues i :=
    fun y hy i => (GaussianLean.eigenvalues_one_add_mem_of_quad' (hherm y)
      (St_quad_bracket_52j Cv n y.1 y.2 (hbn y.1 (hbn' y.1 hy.1) y.2 hy.2)) i).1
  have hkl := abs_klPart_sub_le (hherm z') (hherm z) hc (heig z' hz'B) (heig z hzB) (hSz z' hz'B) (hSz z hzB)
  rw [← CovData.klM_eq_klPart, ← CovData.klM_eq_klPart] at hkl
  have hlip := hCLn z hzB z' hz'B
  have hsq : Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt CL * dist z z' := by
    calc Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt (CL * dist z z' ^ 2) :=
          Real.sqrt_le_sqrt hlip
      _ = Real.sqrt CL * dist z z' := by
          rw [Real.sqrt_mul hCL0, Real.sqrt_sq dist_nonneg]
  have hdd : dist z z' * (Kc + 1) < t := by rwa [lt_div_iff₀ (by linarith)] at hd
  calc |Cv.klM n z.1 z.2 - Cv.klM n z'.1 z'.2|
      ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) := hkl
    _ ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * (Real.sqrt CL * dist z z') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Kc * dist z z' := by rw [hKc]; ring
    _ ≤ dist z z' * (Kc + 1) := by nlinarith [dist_nonneg (x := z) (y := z')]
    _ < t := hdd

end MLEJets.NlBetaW
