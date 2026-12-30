import MLEJets.GridTaper.Companion5bDeltaMuDet
/-!
# Companion Theorem 5(b), step (b): the pilot-score increment `(Δμ)`

(supplement `app:unknownbeta`, Proposition `onestep`, step (b), "uniformity in `β'`", crude form.)

`ŝ_μ(x)_j = D_{jj}^{-1/2}∑_k F_k(x)`, `F_k(x) = (I_k/B_0 - ∑_i (B_i/B_0)μ_i)(B_j/B_0)` (`scoreMu_apply`), `I_k = |X^h_k|²`.

* `scoreMu_diff_le` (pathwise mean value theorem, `deriv_alg`):
  `|ŝ_μ(b)_j - ŝ_μ(β)_j| ≤ |b-β|·D_{jj}^{-1/2}∑_k A(I_kT_k + 1)X_k^{3δ-γ_j}`, `T_k = X_k^{2(β+ρ)}/c`;
* **`scoreMuDiff_isBigOP`**: `ŝ_μ(β̃) - ŝ_μ(β) = O_P(N^a)`, `a = 3d/8 + 17ρ < d/2` (Markov with
  `E I_k ≤ C X_k^{-2β}` (`integral_pgram_le`) and `det_rate`);
* **`thm5b'_of_HB_HSs`**: `Thm5b'` from HB and the score half of HS0 only.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `ŝ_μ(x)_j = D_{jj}^{-1/2}∑_k (I_k/B_0 - ∑_i (B_i/B_0)μ_i)(B_j/B_0)`. -/
lemma scoreMu_apply (N : ℕ) (x : ℝ) (y : Fin (D.n N) → ℝ) (j : Fin (J + 1)) :
    scoreMu D bβ μ β N x y j = (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹ *
      ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) y) / Bh D bβ N x 0 k -
        ∑ i, Bh D bβ N x i k / Bh D bβ N x 0 k * μ i) * (Bh D bβ N x j k / Bh D bβ N x 0 k) := by
  rw [gramDiag_aE_castSucc]
  simp only [scoreMu, invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Zk, dotProduct]
  rfl

/-- **Pathwise mean value bound for the pilot-score increment.** -/
theorem scoreMu_diff_le (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {C c ρ δ t : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (N : ℕ) (y : Fin (D.n N) → ℝ)
    (hmem : ∀ x ∈ Icc (β - ρ) (β + ρ), x ∈ Ioo lo hi ∧ (d : ℝ) < 2 * x) (hδ : 0 ≤ δ)
    (hbd : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ i,
      |dBh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i) + δ) ∧
      |Bh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i) + δ))
    (hlow : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), c * (1 + ‖freqPt D.L k‖) ^ (-t) ≤ Bh D bβ N x 0 k)
    {b : ℝ} (hb : |b - β| ≤ ρ) (j : Fin (J + 1)) :
    |scoreMu D bβ μ β N b y j - scoreMu D bβ μ β N β y j| ≤
      |b - β| * ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹ *
        ∑ k ∈ D.K N, (C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)) *
          (Complex.normSq (coefVal (D.w N k) y) * ((1 + ‖freqPt D.L k‖) ^ t / c) + 1) *
          (((1 + ‖freqPt D.L k‖) ^ δ) ^ 3 * (1 + ‖freqPt D.L k‖) ^ (-(γ j)))) := by
  set Aμ := C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)
  set s := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹
  have hs : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [scoreMu_apply, scoreMu_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hs,
    mul_left_comm (|b - β|) s]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  set I := Complex.normSq (coefVal (D.w N k) y)
  have hI : 0 ≤ I := Complex.normSq_nonneg _
  set X := 1 + ‖freqPt D.L k‖
  have hX1 : 1 ≤ X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  have hX0 : 0 < X := by linarith
  set F : ℝ → ℝ := fun x => (I / Bh D bβ N x 0 k - ∑ i, Bh D bβ N x i k / Bh D bβ N x 0 k * μ i) *
    (Bh D bβ N x j k / Bh D bβ N x 0 k)
  set F' : ℝ → ℝ := fun x =>
    (-(I / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) -
      ∑ i, (dBh D bβ N x i k / Bh D bβ N x 0 k -
        Bh D bβ N x i k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) * μ i) *
      (Bh D bβ N x j k / Bh D bβ N x 0 k) +
    (I / Bh D bβ N x 0 k - ∑ i, Bh D bβ N x i k / Bh D bβ N x 0 k * μ i) *
      (dBh D bβ N x j k / Bh D bβ N x 0 k -
        Bh D bβ N x j k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k))
  have hder : ∀ x ∈ Icc (β - ρ) (β + ρ), HasDerivAt F (F' x) x := by
    intro x hx
    obtain ⟨hxI, hxd⟩ := hmem x hx
    have hB := fun i => A.hasDerivAt_Bh hγ hxI hxd i D N k
    have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le (by positivity) (hlow k hk x hx)
    have hne := hpos.ne'
    have hq : ∀ i, HasDerivAt (fun x => Bh D bβ N x i k / Bh D bβ N x 0 k)
        (dBh D bβ N x i k / Bh D bβ N x 0 k -
          Bh D bβ N x i k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) x := fun i => by
      have := (hB i).div (hB 0) hne
      convert this using 1
      field_simp
    have hz : HasDerivAt (fun x => I / Bh D bβ N x 0 k)
        (-(I / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k))) x := by
      have := (hasDerivAt_const x I).div (hB 0) hne
      convert this using 1
      field_simp
      ring
    have h := (hz.sub (HasDerivAt.sum (u := Finset.univ) fun i _ => (hq i).mul_const (μ i))).mul (hq j)
    convert h using 1
    · funext z; simp only [F, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply]
    · simp only [F', Pi.sub_apply, Finset.sum_apply]
  have hbound : ∀ x ∈ Icc (β - ρ) (β + ρ), |F' x| ≤
      Aμ * (I * (X ^ t / c) + 1) * ((X ^ δ) ^ 3 * X ^ (-(γ j))) := by
    intro x hx
    have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le (by positivity) (hlow k hk x hx)
    have hZ : |I / Bh D bβ N x 0 k| ≤ I * (X ^ t / c) := by
      rw [abs_of_nonneg (div_nonneg hI hpos.le), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hI
      rw [inv_le_comm₀ hpos (by positivity), inv_div]
      have := hlow k hk x hx
      rwa [Real.rpow_neg hX0.le, ← div_eq_mul_inv] at this
    have hsplit : ∀ i, C * X ^ (-(γ i) + δ) = C * X ^ δ * X ^ (-(γ i)) := fun i => by
      rw [Real.rpow_add hX0]; ring
    refine deriv_alg (fun i => dBh D bβ N x i k / Bh D bβ N x 0 k) (fun i => Bh D bβ N x i k / Bh D bβ N x 0 k)
      μ (fun i => X ^ (-(γ i))) 0 j hZ hC (Real.one_le_rpow hX1 hδ) (fun i => by positivity)
      (fun i => Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith [hγ i]))
      (fun i => (hsplit i) ▸ (hbd k hk x hx i).1) (fun i => (hsplit i) ▸ (hbd k hk x hx i).2)
  have hβmem : β ∈ Icc (β - ρ) (β + ρ) := by
    have := (abs_nonneg _).trans hb; exact ⟨by linarith, by linarith⟩
  have hbmem : b ∈ Icc (β - ρ) (β + ρ) := by
    rcases abs_le.1 hb with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hmvt := (convex_Icc (β - ρ) (β + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (C := Aμ * (I * (X ^ t / c) + 1) * ((X ^ δ) ^ 3 * X ^ (-(γ j))))
    (fun x hx => (hder x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbound x hx) hβmem hbmem
  simp only [Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (mul_comm _ _)

/-- Integrability and expectation of `r∑_j s_j∑_k A(I_kT_k + 1)Q_{jk}`. -/
lemma integral_lin_pgram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι κ : Type*} (Js : Finset ι) (Ks : Finset κ) (I : κ → Ω → ℝ) (hI : ∀ k, Integrable (I k) P)
    (r A : ℝ) (s : ι → ℝ) (T : κ → ℝ) (Q : ι → κ → ℝ) :
    Integrable (fun ω => r * ∑ j ∈ Js, s j * ∑ k ∈ Ks, A * (I k ω * T k + 1) * Q j k) P ∧
    ∫ ω, r * ∑ j ∈ Js, s j * ∑ k ∈ Ks, A * (I k ω * T k + 1) * Q j k ∂P =
      r * ∑ j ∈ Js, s j * ∑ k ∈ Ks, A * ((∫ ω, I k ω ∂P) * T k + 1) * Q j k := by
  have hk : ∀ j k, Integrable (fun ω => A * (I k ω * T k + 1) * Q j k) P := fun j k =>
    ((((hI k).mul_const (T k)).add (integrable_const 1)).const_mul A).mul_const (Q j k)
  have hj : ∀ j, Integrable (fun ω => s j * ∑ k ∈ Ks, A * (I k ω * T k + 1) * Q j k) P := fun j =>
    (integrable_finsetSum Ks fun k _ => hk j k).const_mul (s j)
  refine ⟨(integrable_finsetSum Js fun j _ => hj j).const_mul r, ?_⟩
  rw [integral_const_mul, integral_finsetSum Js fun j _ => hj j]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum Ks fun k _ => hk j k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul, integral_add ((hI k).mul_const _) (integrable_const _),
    integral_mul_const, integral_const]
  simp

/-- **`(Δμ)`: the pilot-score increment** `ŝ_μ(β̃) - ŝ_μ(β) = O_P(N^a)` for some `0 ≤ a < d/2`
(paper step (b), "uniformity in `β'`"; here `a = 3d/8 + 17ρ`). -/
theorem scoreMuDiff_isBigOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    ∃ a, 0 ≤ a ∧ a < (d : ℝ) / 2 ∧ IsBigOP P atTop
      (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
        scoreMu D bβ μ β N β (ξ N ω).ofLp) (fun N => Nh D N ^ a) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  set m := min (min (β - lo) (hi - β)) (min ((2 * β - d) / 2) ((d : ℝ) / 2))
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
    (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ (d : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := m / 200
  have hρ : 0 < ρ := by positivity
  have hlo' : lo < β - ρ := by simp only [ρ]; linarith
  have hhi' : β + ρ < hi := by simp only [ρ]; linarith
  have hd : (d : ℝ) < 2 * (β - ρ) - ρ := by simp only [ρ]; linarith
  have hdρ : (d : ℝ) < 2 * (β - ρ) := by linarith
  set δ := 4 * ρ + ρ
  have hδ : 0 ≤ δ := by positivity
  set κ := 2 * ρ + 3 * δ
  have hκ : 0 ≤ κ := by positivity
  set a := 3 * (d : ℝ) / 8 + κ
  have ha0 : 0 ≤ a := by positivity
  have had : a < (d : ℝ) / 2 := by simp only [a, κ, δ, ρ]; linarith
  refine ⟨a, ha0, had, ?_⟩
  set t := 2 * (β + ρ)
  have hmem : ∀ x ∈ Icc (β - ρ) (β + ρ), x ∈ Ioo lo hi ∧ (d : ℝ) < 2 * x := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1]⟩
  choose C1 hC1 h1 hh1 hb1 using fun i => dBh_ratio_le Mo A hρ.le hlo' hhi' hρ hd i
  choose C2 hC2 h2 hh2 hb2 using fun i => Bh_ratio_le Mo A hρ.le hlo' hhi' hρ hd i
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_unif Mo A hρ.le hlo' hhi' hdρ
  obtain ⟨Cp, hCp0, hCp⟩ := integral_pgram_le Mo ξ hξ
  choose Cd hCd using fun j => det_rate (μ := μ) R Mo A hκ j
  set C := ∑ i, (C1 i + C2 i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => add_nonneg (hC1 i) (hC2 i)
  have hCi : ∀ i, C1 i ≤ C ∧ C2 i ≤ C := fun i =>
    ⟨(le_add_of_nonneg_right (hC2 i)).trans (Finset.single_le_sum (f := fun i => C1 i + C2 i)
        (fun i _ => add_nonneg (hC1 i) (hC2 i)) (Finset.mem_univ i)),
     (le_add_of_nonneg_left (hC1 i)).trans (Finset.single_le_sum (f := fun i => C1 i + C2 i)
        (fun i _ => add_nonneg (hC1 i) (hC2 i)) (Finset.mem_univ i))⟩
  set Aμ := C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)
  have hAμ : 0 ≤ Aμ := by positivity
  set r := pilotRateH D
  set Xk : ℕ → (Fin d → ℤ) → ℝ := fun N k => 1 + ‖freqPt D.L k‖
  set s : ℕ → Fin (J + 1) → ℝ := fun N j => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹
  have hs0 : ∀ N j, 0 ≤ s N j := fun N j => inv_nonneg.2 (Real.sqrt_nonneg _)
  set Ik : ∀ N, (Fin d → ℤ) → Ω N → ℝ := fun N k ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)
  set Y : ∀ N, Ω N → ℝ := fun N ω => |r N| * ∑ j, s N j * ∑ k ∈ D.K N,
    Aμ * (Ik N k ω * (Xk N k ^ t / c) + 1) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))
  have hX1 : ∀ N k, 1 ≤ Xk N k := fun N k => by simp only [Xk]; linarith [norm_nonneg (freqPt D.L k)]
  have hterm0 : ∀ N ω j k, 0 ≤ Aμ * (Ik N k ω * (Xk N k ^ t / c) + 1) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j))) :=
    fun N ω j k => by
      have := hX1 N k
      have : 0 ≤ Ik N k ω := Complex.normSq_nonneg _
      have : 0 ≤ Xk N k := by linarith
      positivity
  have hinner0 : ∀ N ω j, 0 ≤ s N j * ∑ k ∈ D.K N,
      Aμ * (Ik N k ω * (Xk N k ^ t / c) + 1) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j))) := fun N ω j =>
    mul_nonneg (hs0 N j) (Finset.sum_nonneg fun k _ => hterm0 N ω j k)
  have hY0 : ∀ N ω, 0 ≤ Y N ω := fun N ω =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => hinner0 N ω j)
  have hIint : ∀ N k, Integrable (Ik N k) (P N) := fun N k =>
    (hξ N).integrable_comp ((memLp_normSq_coefVal (D.S f N) (D.w N k)).integrable one_le_two)
  -- the event `|β̃ - β| ≤ |r_N|`
  set E : ∀ N, Set (Ω N) := fun N => {ω | |βt N (ξ N ω).ofLp - β| ≤ |r N|}
  have hE : Tendsto (fun N => P N (E N)ᶜ) atTop (𝓝 0) := by
    refine (hβ 1 one_pos).congr fun N => ?_
    congr 1
    ext ω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, one_mul, Real.norm_eq_abs]
  have hsmall : ∀ᶠ N in atTop, |r N| ≤ ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact (this.eventually (gt_mem_nhds hρ)).mono fun _ h => h.le
  have hh : ∀ᶠ N in atTop, D.h N ≤ h₀ ∧ ∀ i, D.h N ≤ h1 i ∧ D.h N ≤ h2 i := by
    have ht := Mo.design.h_tendsto
    refine (ht.eventually (gt_mem_nhds hh₀)).and (eventually_all.2 fun i =>
      (ht.eventually (gt_mem_nhds (hh1 i))).and (ht.eventually (gt_mem_nhds (hh2 i)))) |>.mono ?_
    exact fun N h => ⟨h.1.le, fun i => ⟨(h.2 i).1.le, (h.2 i).2.le⟩⟩
  -- pathwise domination
  have hle : ∀ᶠ N in atTop, ∀ ω ∈ E N, ‖scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      scoreMu D bβ μ β N β (ξ N ω).ofLp‖ ≤ ‖Y N ω‖ := by
    filter_upwards [hsmall, hh] with N hrN hhN ω hω
    rw [Real.norm_of_nonneg (hY0 N ω)]
    refine (pi_norm_le_iff_of_nonneg (hY0 N ω)).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hb : |βt N (ξ N ω).ofLp - β| ≤ ρ := (show _ ≤ |r N| from hω).trans hrN
    have hbd : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ i,
        |dBh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i) + δ) ∧
        |Bh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i) + δ) := by
      intro k hk x hx i
      have hX : 0 ≤ (1 + ‖freqPt D.L k‖) ^ (-(γ i) + δ) := by positivity
      exact ⟨(hb1 i N (hhN.2 i).1 k hk x hx).trans (mul_le_mul_of_nonneg_right (hCi i).1 hX),
        (hb2 i N (hhN.2 i).2 k hk x hx).trans (mul_le_mul_of_nonneg_right (hCi i).2 hX)⟩
    have h := scoreMu_diff_le (μ := μ) A hγ hc hC N (ξ N ω).ofLp hmem hδ hbd
      (fun k _ x hx => hlow N hhN.1 x hx k) hb j
    refine h.trans ?_
    calc _ ≤ |r N| * (s N j * ∑ k ∈ D.K N, Aμ * (Ik N k ω * (Xk N k ^ t / c) + 1) *
          ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))) :=
          mul_le_mul_of_nonneg_right hω (hinner0 N ω j)
      _ ≤ Y N ω := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => s N j * ∑ k ∈ D.K N, Aμ * (Ik N k ω * (Xk N k ^ t / c) + 1) *
            ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))) (fun j _ => hinner0 N ω j) (Finset.mem_univ j))
          (abs_nonneg _)
  -- Markov
  set Cf := Aμ * (Cp / c + 1) * ∑ j, Cd j
  have hY : IsBigOP P atTop Y (fun N => Nh D N ^ a) := by
    refine isBigOP_of_integral_le_mul' hY0 (fun N => (integral_lin_pgram (P := P N) Finset.univ (D.K N) (Ik N)
      (hIint N) (|r N|) Aμ (s N) (fun k => Xk N k ^ t / c) (fun j k => (Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))).1)
      (Eventually.of_forall fun N => Real.rpow_pos_of_pos (div_pos (mul_pos Mo.design.c_pos Real.pi_pos)
        (Mo.design.h_pos N)) a) (C := Cf) ?_
    have hhp : ∀ᶠ N in atTop, D.h N ≤ min 1 ((2 - D.c) * π) := by
      have hc1 : D.c < 1 := Mo.design.c_lt_one
      have : 0 < min 1 ((2 - D.c) * π) := lt_min one_pos (mul_pos (by linarith) Real.pi_pos)
      exact (Mo.design.h_tendsto.eventually (gt_mem_nhds this)).mono fun _ h => h.le
    filter_upwards [hhp, eventually_all.2 hCd] with N hN hCdN
    rw [(integral_lin_pgram (P := P N) Finset.univ (D.K N) (Ik N) (hIint N) (|r N|) Aμ (s N)
      (fun k => Xk N k ^ t / c) (fun j k => (Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))).2]
    have hpt : ∀ j, ∀ k ∈ D.K N, Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk N k ^ t / c) + 1) *
        ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j))) ≤ Aμ * (Cp / c + 1) * Xk N k ^ (-(γ j) + κ) := by
      intro j k hk
      have hX1' := hX1 N k
      have hX0 : 0 < Xk N k := by linarith
      have hEI : ∫ ω, Ik N k ω ∂(P N) ≤ Cp * Xk N k ^ (-(2 * β)) := hCp N hN k hk
      have hEI0 : 0 ≤ ∫ ω, Ik N k ω ∂(P N) := integral_nonneg fun ω => Complex.normSq_nonneg _
      have e1 : Xk N k ^ (-(2 * β)) * Xk N k ^ t = Xk N k ^ (2 * ρ) := by
        rw [← Real.rpow_add hX0]; congr 1; simp only [t]; ring
      have h2ρ : 1 ≤ Xk N k ^ (2 * ρ) := Real.one_le_rpow hX1' (by positivity)
      have hA1 : (∫ ω, Ik N k ω ∂(P N)) * (Xk N k ^ t / c) + 1 ≤ (Cp / c + 1) * Xk N k ^ (2 * ρ) := by
        calc (∫ ω, Ik N k ω ∂(P N)) * (Xk N k ^ t / c) + 1 ≤ Cp * Xk N k ^ (-(2 * β)) * (Xk N k ^ t / c) + 1 := by
              gcongr
          _ = Cp / c * Xk N k ^ (2 * ρ) + 1 := by rw [← e1]; field_simp
          _ ≤ Cp / c * Xk N k ^ (2 * ρ) + Xk N k ^ (2 * ρ) := by linarith
          _ = _ := by ring
      have e2 : Xk N k ^ (2 * ρ) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j))) = Xk N k ^ (-(γ j) + κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
        congr 1; simp only [κ]; push_cast; ring
      calc Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk N k ^ t / c) + 1) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))
          ≤ Aμ * ((Cp / c + 1) * Xk N k ^ (2 * ρ)) * ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j))) := by
            gcongr
        _ = Aμ * (Cp / c + 1) * Xk N k ^ (-(γ j) + κ) := by rw [← e2]; ring
    have hK : Aμ * (Cp / c + 1) ≥ 0 := by positivity
    calc |r N| * ∑ j, s N j * ∑ k ∈ D.K N, Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk N k ^ t / c) + 1) *
          ((Xk N k ^ δ) ^ 3 * Xk N k ^ (-(γ j)))
        ≤ |r N| * ∑ j, s N j * ∑ k ∈ D.K N, Aμ * (Cp / c + 1) * Xk N k ^ (-(γ j) + κ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hpt j k hk) (hs0 N j)) (abs_nonneg _)
      _ = Aμ * (Cp / c + 1) * ∑ j, |r N| * (s N j * ∑ k ∈ D.K N, Xk N k ^ (-(γ j) + κ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ Aμ * (Cp / c + 1) * ∑ j, Cd j * Nh D N ^ a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hCdN j) hK
      _ = Cf * Nh D N ^ a := by simp only [Cf]; rw [← Finset.sum_mul]; ring
  exact isBigOP_of_le_on E hE hle hY

/-- **`Thm5b'` from HB and the score half of HS0** (`ŝ^{c₀} - s^e = o_P(1)`, paper steps (a), (c), (d)): the
pilot-score increment `(Δμ)` is now proved (`scoreMuDiff_isBigOP`). -/
theorem thm5b'_of_HB_HSs
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HSs : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_HB_scoreMuDiff HB (fun R Mo A _ _ _ _ ξ hξ βt _ hβ => scoreMuDiff_isBigOP R Mo A ξ hξ βt hβ) HSs

end Microergodic.C5b
