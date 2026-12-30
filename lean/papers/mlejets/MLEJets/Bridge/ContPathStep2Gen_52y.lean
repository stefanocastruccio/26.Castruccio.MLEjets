import Mathlib
import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.Bridge.ContPathConjJ0_52s

/-!
# Companion `thm:clt`, Step 2, items 2 and 4 for any `J`: the lattice argument

Companion paper, proof of `thm:clt`, Step 2, items 2 (symmetrization) and 4 (conjugate terms), for `J` arbitrary and
both the interior (`2γ_j < d`) and the boundary (`2γ_J = d`) rates. This is the port of the grid proofs
(`GridTaper/CompanionStep2J.lean`, `GridTaper/CompanionSymmJ.lean`) to the continuous-path setting, stated for
fixed (`N`-independent) regressors `a : Λ → ℝ^p` on the frequency sets `𝒦_N = freqSet d L K₀ (R N)`, `R N → ∞`.
In the continuous-path case there is no aliasing, so the grid's `O(h^M)` errors are absent.

The inputs (`Step2GenHyp_52y`): `a` bounded, (C1) `|a_j(k)| ≤ C|k|^{-γ_j}`, `0 ≤ 2γ_j ≤ d`, the lower rates
`D_{N,jj} ≥ c·envRate(d, γ_j, R_N)` (`R^{d-2γ_j}` or `log R`), `H̃_N → G ≻ 0`. Item 2 also needs the slow variation
of the regressors (`RegSlowC_52y`); the correlations are bounded by a summable `q`:
`|r_{kℓ}|² ≤ q(ℓ - k)`, `|p_{kℓ}|² ≤ q(k + ℓ)` (Lemma `lem:loc`).

* `bad_a_tendsto_52y`, `bad_uW_tendsto_52y`: the weight mass on a fixed ball and a boundary layer vanishes
  (Lemma `lem:noconc`, library `layer_ratio_tendsto`);
* **`step2_conj_gen_52y`** (item 4);
* `symm_a_tendsto_52y`, **`step2_symm_gen_52y`** (item 2).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix Real Metric
open scoped Topology

namespace MLEJets.ContPathBridgeR52y

open GaussianLean

variable {d p : ℕ}

/-- **Lower rates of `D_{N,jj}`** in the envelope form: `c·envRate(d, γ_j, R_N) ≤ D_{N,jj}` eventually. -/
def DiagRateC_52y (L K₀ : ℝ) (R : ℕ → ℝ) (a : (Fin d → ℤ) → Fin p → ℝ) (γ : Fin p → ℝ) : Prop :=
  ∀ j, ∃ c > 0, ∀ᶠ N in atTop, c * envRate d (γ j) (R N) ≤ gramDiag (freqSet d L K₀ (R N)) a j

/-- **Slow variation of the regressors on the lattice**: `|a_j(k) - a_j(ℓ)| ≤ ε|k|^{-γ_j}` for `|ℓ - k| ≤ r`,
`|k| ≥ ρ(ε, r)`. -/
def RegSlowC_52y (L : ℝ) (a : (Fin d → ℤ) → Fin p → ℝ) (γ : Fin p → ℝ) : Prop :=
  ∀ j, ∀ ε > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ k l : Fin d → ℤ, ρ ≤ ‖freqPt L k‖ → ‖freqPt L (l - k)‖ ≤ r →
    |a k j - a l j| ≤ ε * ‖freqPt L k‖ ^ (-γ j)

/-- The common inputs of Step 2, items 2 and 4. -/
structure Step2GenHyp_52y (L K₀ : ℝ) (R : ℕ → ℝ) (a : (Fin d → ℤ) → Fin p → ℝ) (γ : Fin p → ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  d_pos : 0 < d
  L_pos : 0 < L
  K0_pos : 0 < K₀
  R_tendsto : Tendsto R atTop atTop
  gamma_nonneg : ∀ j, 0 ≤ γ j
  gamma_le : ∀ j, 2 * γ j ≤ d
  reg_bdd : ∃ A, ∀ k j, |a k j| ≤ A
  C1 : ∃ C, ∀ k j, K₀ ≤ ‖freqPt L k‖ → |a k j| ≤ C * ‖freqPt L k‖ ^ (-γ j)
  diag_rate : DiagRateC_52y L K₀ R a γ
  gram_posDef : G.PosDef
  normGram_tendsto : Tendsto (fun N => normGram (freqSet d L K₀ (R N)) a) atTop (𝓝 G)

lemma abs_mul_abs_mul_le_52y {x y q B : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ B) :
    |x| * |y| * q ≤ (x ^ 2 * B + y ^ 2 * B) / 2 := by
  have hab : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hB0 : 0 ≤ B := hq0.trans hq
  calc |x| * |y| * q ≤ |x| * |y| * B := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ (x ^ 2 + y ^ 2) / 2 * B := mul_le_mul_of_nonneg_right hab hB0
    _ = _ := by ring

lemma sum_sum_sym_52y {ι : Type*} (K : Finset ι) (u : ι → ℝ) (B : ι → ι → ℝ) :
    ∑ k ∈ K, ∑ l ∈ K, (u k ^ 2 * B k l + u l ^ 2 * B l k) / 2 = ∑ k ∈ K, u k ^ 2 * ∑ l ∈ K, B k l := by
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => u l ^ 2 * B l k / 2), ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `envRate(d, γ, R_N) → ∞` for `2γ ≤ d`. -/
lemma envRate_tendsto_52y {γ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun N => envRate d γ (R N)) atTop atTop := by
  by_cases h : 2 * γ < d
  · simp only [envRate, h, ite_true]
    exact (tendsto_rpow_atTop (by linarith)).comp hR
  · simp only [envRate, h, ite_false]
    exact Real.tendsto_log_atTop.comp hR

namespace Step2GenHyp_52y

variable {L K₀ : ℝ} {R : ℕ → ℝ} {a : (Fin d → ℤ) → Fin p → ℝ} {γ : Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
  (H : Step2GenHyp_52y L K₀ R a γ G)
include H

/-- `D_{N,jj} → ∞`. -/
theorem diag_tendsto_52y (j : Fin p) :
    Tendsto (fun N => gramDiag (freqSet d L K₀ (R N)) a j) atTop atTop := by
  obtain ⟨c, hc, hev⟩ := H.diag_rate j
  exact tendsto_atTop_mono' atTop hev (Tendsto.const_mul_atTop hc (envRate_tendsto_52y H.R_tendsto))

/-- `a_j(k)² ≤ C²|k|^{-2γ_j}` on `𝒦_N`. -/
lemma a_sq_le_52y : ∃ C, ∀ N, ∀ k ∈ freqSet d L K₀ (R N), ∀ j,
    a k j ^ 2 ≤ C ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) := by
  obtain ⟨C, hC⟩ := H.C1
  refine ⟨C, fun N k hk j => ?_⟩
  have hkm := (mem_freqSet H.L_pos).1 hk
  rw [← sq_mul_rpow_neg (norm_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC k j hkm.2.1) 2

/-- **The regressor mass on the bad frequencies vanishes**: `∑_{k bad} a_j(k)²/D_{N,jj} → 0`, the bad frequencies
being a fixed ball and the boundary layer of width `r` (Lemma `lem:noconc`). -/
theorem bad_a_tendsto_52y (j : Fin p) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), if (‖freqPt L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r) then
      a k j ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j else 0) atTop (𝓝 0) := by
  classical
  have hL := H.L_pos
  obtain ⟨C, hC⟩ := H.a_sq_le_52y
  obtain ⟨A, hA⟩ := H.reg_bdd
  have hDt := H.diag_tendsto_52y j
  have hlay := layer_ratio_tendsto H.d_pos hL H.K0_pos (H.gamma_nonneg j) (H.gamma_le j) H.R_tendsto
    (H.diag_rate j) r
  set ρ' := max ρ 0
  set Cb := (ρ' * L / π + 1) ^ d
  have hball : Tendsto (fun N => Cb * A ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDt
  have hlim := hball.add (hlay.const_mul (C ^ 2))
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k _ => ?_) ?_ hlim
  · split_ifs
    · exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
  filter_upwards [hDt.eventually_gt_atTop 0] with N hDN
  set KN := freqSet d L K₀ (R N)
  set Dj := gramDiag KN a j
  set g : (Fin d → ℤ) → ℝ := fun k => a k j ^ 2 / Dj
  have hg0 : ∀ k, 0 ≤ g k := fun k => div_nonneg (sq_nonneg _) hDN.le
  have hsplit : ∀ k ∈ KN, (if (‖freqPt L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / L) KN r) then g k else 0) ≤
      (if ‖freqPt L k‖ < ρ then g k else 0) + (if k ∈ bdryLayer (2 * π / L) KN r then g k else 0) := by
    intro k _
    by_cases h1 : ‖freqPt L k‖ < ρ <;> by_cases h2 : k ∈ bdryLayer (2 * π / L) KN r <;>
      simp [h1, h2, hg0 k]
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  refine add_le_add ?_ ?_
  · have hcard : ((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) ≤ Cb :=
      TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
        ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
    calc ∑ k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), g k
        ≤ ∑ _k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), A ^ 2 / Dj := by
          refine Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ hDN.le
          have := hA k j
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) * (A ^ 2 / Dj) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cb * (A ^ 2 / Dj) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cb * A ^ 2 / Dj := by ring
  · have hsub : KN.filter (fun k => k ∈ bdryLayer (2 * π / L) KN r) = bdryLayer (2 * π / L) KN r := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk => bdryLayer_subset _ _ _ hk
    rw [hsub, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ hDN.le
    exact hC N k (bdryLayer_subset _ _ _ hk) j

/-- **The weight mass on the bad frequencies vanishes**: `∑_{k bad} u_t(k)² → 0`. -/
theorem bad_uW_tendsto_52y (t : Fin p → ℝ) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ (freqSet d L K₀ (R N)).filter (fun k => ‖freqPt L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r), uW (freqSet d L K₀ (R N)) a t k ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hev⟩ := Microergodic.CompanionLoc.uW_sq_le_sum (K := fun N => freqSet d L K₀ (R N))
    (a := fun _ => a) H.gram_posDef H.diag_tendsto_52y H.normGram_tendsto t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ freqSet d L K₀ (R N), if (‖freqPt L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r) then
        a k j ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j else 0)
      atTop (𝓝 (∑ _j : Fin p, C * 0)) :=
    tendsto_finsetSum _ fun j _ => (H.bad_a_tendsto_52y j ρ r).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hlim
  filter_upwards [hev] with N hN
  calc _ ≤ ∑ k ∈ (freqSet d L K₀ (R N)).filter (fun k => ‖freqPt L k‖ < ρ ∨
        k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r),
        C * ∑ j, a k j ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j := Finset.sum_le_sum fun k _ => hN k
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

/-- **Step 2, the conjugate terms, for any `J`** (continuous path): if `0 ≤ P_{kℓ} ≤ q(k + ℓ)` on `𝒦_N` with `q`
summable, then `∑_{k,ℓ ∈ 𝒦_N} |u_t(k)||u_t(ℓ)| P_{kℓ} → 0`. -/
theorem step2_conj_gen_52y {q : (Fin d → ℤ) → ℝ} (hq0 : ∀ m, 0 ≤ q m) (hqs : Summable q)
    {P : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hP : ∀ N, ∀ k ∈ freqSet d L K₀ (R N), ∀ l ∈ freqSet d L K₀ (R N), 0 ≤ P k l ∧ P k l ≤ q (k + l))
    (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N),
      |uW (freqSet d L K₀ (R N)) a t k| * |uW (freqSet d L K₀ (R N)) a t l| * P k l) atTop (𝓝 0) := by
  classical
  have hL := H.L_pos
  have hd := H.d_pos
  set aL := 2 * π / L with ha_def
  have ha : 0 < aL := by positivity
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hinj : ∀ (k : Fin d → ℤ) (A : Finset (Fin d → ℤ)), Set.InjOn (fun l => k + l) A :=
    fun k A x _ y _ hxy => by simpa using hxy
  set X : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ l ∈ freqSet d L K₀ (R N), q (k + l)
  have hXsplit : ∀ N k, X N k = ∑ m ∈ (freqSet d L K₀ (R N)).image (fun l => k + l), q m := by
    intro N k
    simp only [X]
    rw [Finset.sum_image (hinj k _)]
  have hqK : ∀ N k, ∑ m ∈ (freqSet d L K₀ (R N)).image (fun l => k + l), q m ≤ Q := fun N k =>
    sum_le_hasSum _ (fun m _ => hq0 m) hq
  have hS := tendsto_sum_uW_sq' (K := fun N => freqSet d L K₀ (R N)) (a := fun _ => a) H.gram_posDef
    H.diag_tendsto_52y H.normGram_tendsto t
  have hlim : Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), uW (freqSet d L K₀ (R N)) a t k ^ 2 * X N k)
      atTop (𝓝 0) := by
    refine Microergodic.CompanionLoc.wsum_tendsto_of_good (fun N => freqSet d L K₀ (R N))
      (fun r N k => ‖freqPt L k‖ < r ∨ k ∈ bdryLayer aL (freqSet d L K₀ (R N)) r)
      (fun N k => uW (freqSet d L K₀ (R N)) a t k ^ 2) X (fun _ _ => sq_nonneg _)
      (W := t ⬝ᵥ (G⁻¹ *ᵥ t) + 1) (B := Q)
      ((hS.eventually (gt_mem_nhds (lt_add_one _))).mono fun N h => h.le) ?_ ?_ ?_
    · exact Eventually.of_forall fun N k _ =>
        ⟨Finset.sum_nonneg fun l _ => hq0 _, by rw [hXsplit]; exact hqK N k⟩
    · intro ε hε
      obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q (by positivity :
        (0 : ℝ) < ε / 4)))
      set R1 := ∑ m ∈ s1, ‖freqPt L m‖
      have hR1 : ∀ m ∈ s1, ‖freqPt L m‖ ≤ R1 := fun m hm =>
        Finset.single_le_sum (f := fun m => ‖freqPt L m‖) (fun _ _ => norm_nonneg _) hm
      set q0 : ℕ := ⌈R1 / aL⌉₊ + 1
      have hq0' : R1 < aL * q0 := by
        have h1 : R1 / aL ≤ ⌈R1 / aL⌉₊ := Nat.le_ceil _
        have h2 : R1 ≤ aL * ⌈R1 / aL⌉₊ := by rwa [div_le_iff₀ ha, mul_comm] at h1
        simp only [q0]; push_cast; nlinarith
      refine ⟨aL * q0, Eventually.of_forall fun N k hk hgood => ?_⟩
      push Not at hgood
      have hlex : ∀ m ∈ freqSet d L K₀ (R N), lexPos m := fun m hm => ((mem_freqSet hL).1 hm).1
      have hk0 : ¬ (k ⟨0, hd⟩ < (q0 : ℤ)) := fun hlt => hgood.2 (mem_bdryLayer_of_coord ha hd hlex hk hlt)
      push Not at hk0
      have hk0' : (q0 : ℝ) ≤ (k ⟨0, hd⟩ : ℝ) := by exact_mod_cast hk0
      set T' := (freqSet d L K₀ (R N)).image (fun l => k + l)
      have hdisj : Disjoint s1 T' := by
        rw [Finset.disjoint_left]
        intro m hm hmT
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmT
        have h1 := coord_le_norm_add ha hd (hlex k hk) (hlex l hl)
        have h2 := hR1 _ hm
        have h3 : aL * (q0 : ℝ) ≤ aL * (k ⟨0, hd⟩ : ℝ) := mul_le_mul_of_nonneg_left hk0' ha.le
        linarith
      have e1 := hs1 (s1 ∪ T') Finset.subset_union_left
      have e2 := hs1 s1 le_rfl
      rw [Real.dist_eq, Finset.sum_union hdisj] at e1
      rw [Real.dist_eq] at e2
      have := abs_lt.1 e1
      have := abs_lt.1 e2
      rw [hXsplit]
      linarith
    · intro r
      simpa only [Finset.sum_filter] using H.bad_uW_tendsto_52y t r r
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (by positivity) (hP N k hk l hl).1) ?_ hlim
  refine Eventually.of_forall fun N => ?_
  calc ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N),
        |uW (freqSet d L K₀ (R N)) a t k| * |uW (freqSet d L K₀ (R N)) a t l| * P k l
      ≤ ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N),
          (uW (freqSet d L K₀ (R N)) a t k ^ 2 * q (k + l) + uW (freqSet d L K₀ (R N)) a t l ^ 2 * q (l + k)) / 2 :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => by
          rw [add_comm l k]
          exact abs_mul_abs_mul_le_52y (hP N k hk l hl).1 (hP N k hk l hl).2
    _ = ∑ k ∈ freqSet d L K₀ (R N), uW (freqSet d L K₀ (R N)) a t k ^ 2 * X N k :=
        sum_sum_sym_52y _ _ (fun k l => q (k + l))


set_option maxHeartbeats 1000000 in
/-- **The symmetric Step-2 term per regressor**: `∑_{k,ℓ} r_{kℓ} (a_j(k) - a_j(ℓ))²/D_{N,jj} → 0` when
`0 ≤ r_{kℓ} ≤ q(ℓ - k)`, `q` summable (near pairs: slow variation and the mass bound `∑_k |k|^{-2γ_j} = O(D_{N,jj})`;
far pairs: the tail of `q` and `∑_k a_j(k)² = D_{N,jj}`; a fixed ball: `D_{N,jj} → ∞`). -/
theorem symm_a_tendsto_52y (hreg : RegSlowC_52y L a γ) {q : (Fin d → ℤ) → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hqs : Summable q) {rS : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hr : ∀ N, ∀ k ∈ freqSet d L K₀ (R N), ∀ l ∈ freqSet d L K₀ (R N), 0 ≤ rS k l ∧ rS k l ≤ q (l - k))
    (j : Fin p) :
    Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N), rS k l *
      ((a k j - a l j) ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j)) atTop (𝓝 0) := by
  classical
  have hL := H.L_pos
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  have hrow : ∀ N k, ∑ l ∈ freqSet d L K₀ (R N), q (l - k) ≤ Q := by
    intro N k
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (fun x _ y _ hxy => by simpa using hxy)]
    exact sum_le_hasSum _ (fun m _ => hq0 m) hq
  have hDt := H.diag_tendsto_52y j
  obtain ⟨Bm, hBm⟩ := env_mass_freqSet H.d_pos hL H.K0_pos (H.gamma_nonneg j) (H.gamma_le j) H.R_tendsto
    (H.diag_rate j)
  obtain ⟨A, hA⟩ := H.reg_bdd
  have hnn : ∀ N, 0 ≤ ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N), rS k l *
      ((a k j - a l j) ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j) := fun N =>
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => mul_nonneg (hr N k hk l hl).1
      (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε0 := b / 32
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε0))
  set r := ∑ m ∈ s1, ‖freqPt L m‖
  have hR1 : ∀ m ∈ s1, ‖freqPt L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt L m‖) (fun _ _ => norm_nonneg _) hm
  have htail : ∀ T : Finset (Fin d → ℤ), (∀ m ∈ T, r < ‖freqPt L m‖) → ∑ m ∈ T, q m < 2 * ε0 := by
    intro T hT
    have hdisj : Disjoint s1 T := by
      rw [Finset.disjoint_left]
      intro m hm hmT
      exact absurd (hR1 m hm) (not_le.2 (hT m hmT))
    have e1 := hs1 (s1 ∪ T) Finset.subset_union_left
    have e2 := hs1 s1 le_rfl
    rw [Real.dist_eq, Finset.sum_union hdisj] at e1
    rw [Real.dist_eq] at e2
    have := abs_lt.1 e1
    have := abs_lt.1 e2
    linarith
  have hfar_row : ∀ N k, ∑ l ∈ freqSet d L K₀ (R N), (if r < ‖freqPt L (l - k)‖ then q (l - k) else 0) ≤
      2 * ε0 := by
    intro N k
    rw [← Finset.sum_filter]
    have h1 := htail (((freqSet d L K₀ (R N)).filter fun l => r < ‖freqPt L (l - k)‖).image fun l => l - k)
      fun m hm => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hl).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    exact h1.le
  have hfar_col : ∀ N l, ∑ k ∈ freqSet d L K₀ (R N), (if r < ‖freqPt L (l - k)‖ then q (l - k) else 0) ≤
      2 * ε0 := by
    intro N l
    rw [← Finset.sum_filter]
    have h1 := htail (((freqSet d L K₀ (R N)).filter fun k => r < ‖freqPt L (l - k)‖).image fun k => l - k)
      fun m hm => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hk).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    exact h1.le
  set Bm' := max Bm 0
  have hBm' : 0 ≤ Bm' := le_max_right _ _
  set η := min 1 (b / (8 * (Bm' + 1) * (Q + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηb : η * (Bm' * (Q + 1)) ≤ b / 8 := by
    have h1 : η ≤ b / (8 * (Bm' + 1) * (Q + 1)) := min_le_right _ _
    calc η * (Bm' * (Q + 1)) ≤ b / (8 * (Bm' + 1) * (Q + 1)) * ((Bm' + 1) * (Q + 1)) :=
          mul_le_mul h1 (by nlinarith) (by positivity) (by positivity)
      _ = b / 8 := by field_simp
  obtain ⟨ρ, Hr⟩ := hreg j η hη r
  set ρ' := max ρ 0
  set Cb := (ρ' * L / π + 1) ^ d
  have hball : Tendsto (fun N => Cb * (4 * A ^ 2) * (Q + 1) / gramDiag (freqSet d L K₀ (R N)) a j) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDt
  filter_upwards [hBm, hball.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < b / 4)),
    hDt.eventually_gt_atTop 0] with N hBN hbN hDN
  set KN := freqSet d L K₀ (R N)
  set Dj := gramDiag KN a j
  -- the pointwise bound
  set F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => if r < ‖freqPt L (l - k)‖ then q (l - k) else 0
  set g2 : (Fin d → ℤ) → ℝ := fun k => if ρ ≤ ‖freqPt L k‖ then η ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) / Dj
    else 0
  set g3 : (Fin d → ℤ) → ℝ := fun k => if ‖freqPt L k‖ < ρ then 4 * A ^ 2 / Dj else 0
  have hg2 : ∀ k, 0 ≤ g2 k := fun k => by simp only [g2]; split_ifs <;> positivity
  have hg3 : ∀ k, 0 ≤ g3 k := fun k => by simp only [g3]; split_ifs <;> positivity
  have hpt : ∀ k ∈ KN, ∀ l ∈ KN, rS k l * ((a k j - a l j) ^ 2 / Dj) ≤
      F k l * (2 * a k j ^ 2 / Dj) + F k l * (2 * a l j ^ 2 / Dj) + q (l - k) * g2 k + q (l - k) * g3 k := by
    intro k hk l hl
    have hs0 := (hr N k hk l hl).1
    have hs := (hr N k hk l hl).2
    have hX0 : 0 ≤ (a k j - a l j) ^ 2 / Dj := div_nonneg (sq_nonneg _) hDN.le
    have hqE : 0 ≤ q (l - k) := hq0 _
    have h2 := mul_nonneg hqE (hg2 k)
    have h3 := mul_nonneg hqE (hg3 k)
    by_cases hfar : r < ‖freqPt L (l - k)‖
    · have hFk : F k l = q (l - k) := by simp only [F, hfar, ↓reduceIte]
      rw [hFk]
      have hsq : (a k j - a l j) ^ 2 / Dj ≤ 2 * a k j ^ 2 / Dj + 2 * a l j ^ 2 / Dj := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a k j + a l j)]) hDN.le
      have := mul_le_mul hs hsq hX0 hqE
      nlinarith
    · have hFk : F k l = 0 := by simp only [F, hfar, ↓reduceIte]
      rw [hFk, zero_mul, zero_mul, zero_add, zero_add]
      push Not at hfar
      by_cases hk2 : ρ ≤ ‖freqPt L k‖
      · have hg : g2 k = η ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) / Dj := by simp only [g2, hk2, ↓reduceIte]
        have hdd := Hr k l hk2 hfar
        have hsq : (a k j - a l j) ^ 2 ≤ η ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) := by
          rw [← sq_mul_rpow_neg (norm_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdd 2
        have hsq' : (a k j - a l j) ^ 2 / Dj ≤ g2 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
      · push Not at hk2
        have hg : g3 k = 4 * A ^ 2 / Dj := by simp only [g3, hk2, ↓reduceIte]
        have hak := hA k j
        have hal := hA l j
        have hsq : (a k j - a l j) ^ 2 ≤ 4 * A ^ 2 := by
          have : |a k j - a l j| ≤ 2 * A := (abs_sub _ _).trans (by linarith)
          nlinarith [abs_nonneg (a k j - a l j), sq_abs (a k j - a l j)]
        have hsq' : (a k j - a l j) ^ 2 / Dj ≤ g3 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
  have hS := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hpt k hk l hl
  simp only [Finset.sum_add_distrib] at hS
  -- the four sums
  have hmass : ∑ k ∈ KN, a k j ^ 2 / Dj = 1 := by
    rw [← Finset.sum_div]; exact div_self hDN.ne'
  have s1b : ∑ k ∈ KN, ∑ l ∈ KN, F k l * (2 * a k j ^ 2 / Dj) ≤ 2 * (2 * ε0) := by
    calc _ = ∑ k ∈ KN, (∑ l ∈ KN, F k l) * (2 * a k j ^ 2 / Dj) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ KN, (2 * ε0) * (2 * a k j ^ 2 / Dj) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfar_row N k) (by positivity)
      _ = 2 * (2 * ε0) * ∑ k ∈ KN, a k j ^ 2 / Dj := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s2b : ∑ k ∈ KN, ∑ l ∈ KN, F k l * (2 * a l j ^ 2 / Dj) ≤ 2 * (2 * ε0) := by
    rw [Finset.sum_comm]
    calc _ = ∑ l ∈ KN, (∑ k ∈ KN, F k l) * (2 * a l j ^ 2 / Dj) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ l ∈ KN, (2 * ε0) * (2 * a l j ^ 2 / Dj) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hfar_col N l) (by positivity)
      _ = 2 * (2 * ε0) * ∑ l ∈ KN, a l j ^ 2 / Dj := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s3b : ∑ k ∈ KN, ∑ l ∈ KN, q (l - k) * g2 k ≤ η * (Bm' * (Q + 1)) := by
    calc _ = ∑ k ∈ KN, (∑ l ∈ KN, q (l - k)) * g2 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ KN, (Q + 1) * (η ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) / Dj) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul ((hrow N k).trans (by linarith)) ?_ (hg2 k)
            (by positivity)
          simp only [g2]; split_ifs
          · exact le_rfl
          · positivity
      _ = (Q + 1) * η ^ 2 / Dj * ∑ k ∈ KN, ‖freqPt L k‖ ^ (-(2 * γ j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Q + 1) * η ^ 2 / Dj * (Bm' * Dj) :=
          mul_le_mul_of_nonneg_left (hBN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDN.le))
            (by positivity)
      _ = η ^ 2 * (Bm' * (Q + 1)) := by field_simp
      _ ≤ η * (Bm' * (Q + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
  have s4b : ∑ k ∈ KN, ∑ l ∈ KN, q (l - k) * g3 k ≤ Cb * (4 * A ^ 2) * (Q + 1) / Dj := by
    calc _ = ∑ k ∈ KN, (∑ l ∈ KN, q (l - k)) * g3 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ KN, (Q + 1) * g3 k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right ((hrow N k).trans (by linarith)) (hg3 k)
      _ = (Q + 1) * ∑ k ∈ KN.filter (fun k => ‖freqPt L k‖ < ρ), 4 * A ^ 2 / Dj := by
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ = (Q + 1) * (((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) * (4 * A ^ 2 / Dj)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q + 1) * (Cb * (4 * A ^ 2 / Dj)) := by
          have hcard : ((KN.filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) ≤ Cb :=
            TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
              ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
          have h4 : 0 ≤ 4 * A ^ 2 / Dj := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard h4) (by positivity)
      _ = _ := by ring
  have hε0b : 8 * ε0 = b / 4 := by simp only [ε0]; ring
  calc _ ≤ _ := hS
    _ ≤ 2 * (2 * ε0) + 2 * (2 * ε0) + η * (Bm' * (Q + 1)) + Cb * (4 * A ^ 2) * (Q + 1) / Dj := by
        gcongr
    _ < b := by linarith

/-- **Step 2, the symmetric term, for any `J`** (continuous path): `∑_{k,ℓ} r_{kℓ}(u_t(k) - u_t(ℓ))² → 0` when
`0 ≤ r_{kℓ} ≤ q(ℓ - k)`, `q` summable, and the regressors vary slowly. -/
theorem step2_symm_gen_52y (hreg : RegSlowC_52y L a γ) {q : (Fin d → ℤ) → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hqs : Summable q) {rS : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hr : ∀ N, ∀ k ∈ freqSet d L K₀ (R N), ∀ l ∈ freqSet d L K₀ (R N), 0 ≤ rS k l ∧ rS k l ≤ q (l - k))
    (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N), rS k l *
      (uW (freqSet d L K₀ (R N)) a t k - uW (freqSet d L K₀ (R N)) a t l) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hev⟩ := Microergodic.CompanionLoc.uW_sub_sq_le_sum (K := fun N => freqSet d L K₀ (R N))
    (a := fun _ => a) H.gram_posDef H.diag_tendsto_52y H.normGram_tendsto t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ freqSet d L K₀ (R N), ∑ l ∈ freqSet d L K₀ (R N), rS k l *
      ((a k j - a l j) ^ 2 / gramDiag (freqSet d L K₀ (R N)) a j)) atTop (𝓝 (∑ _j : Fin p, C * 0)) :=
    tendsto_finsetSum _ fun j _ => (H.symm_a_tendsto_52y hreg hq0 hqs hr j).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (hr N k hk l hl).1 (sq_nonneg _)) ?_ hlim
  filter_upwards [hev] with N hN
  set KN := freqSet d L K₀ (R N)
  calc _ ≤ ∑ k ∈ KN, ∑ l ∈ KN, rS k l * (C * ∑ j, (a k j - a l j) ^ 2 / gramDiag KN a j) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hN k l) (hr N k hk l hl).1
    _ = ∑ k ∈ KN, ∑ l ∈ KN, ∑ j, C * (rS k l * ((a k j - a l j) ^ 2 / gramDiag KN a j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k ∈ KN, ∑ j, ∑ l ∈ KN, C * (rS k l * ((a k j - a l j) ^ 2 / gramDiag KN a j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k ∈ KN, ∑ l ∈ KN, C * (rS k l * ((a k j - a l j) ^ 2 / gramDiag KN a j)) := Finset.sum_comm
    _ = ∑ j, C * ∑ k ∈ KN, ∑ l ∈ KN, rS k l * ((a k j - a l j) ^ 2 / gramDiag KN a j) := by
        simp only [Finset.mul_sum]

end Step2GenHyp_52y

end MLEJets.ContPathBridgeR52y
