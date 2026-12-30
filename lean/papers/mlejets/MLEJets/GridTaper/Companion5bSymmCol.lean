import MLEJets.GridTaper.CompanionSymmJ
/-!
# Step 2, the symmetric term for one regressor column, with a general envelope

`symm_col_tendsto`: `symm_a_tendsto` for any column `x_N(k)` with `D_N = ∑_k x_N(k)²`, an envelope `s_N(k) ≥ 0` of
mass `O(D_N)`, slow variation `(x_N(k) - x_N(ℓ))² ≤ ε² s_N(k)` for `|ℓ - k| ≤ r`, `|k| ≥ ρ(ε, r)`, and
`|x_N| ≤ A_N` with `A_N²/D_N → 0`. The proof is that of `symm_a_tendsto`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson
open AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

set_option maxHeartbeats 1000000 in
/-- **The symmetric Step-2 term for one column with a general envelope.** -/
theorem symm_col_tendsto (x : ℕ → (Fin d → ℤ) → ℝ) (Dj : ℕ → ℝ) (hDj : ∀ N, Dj N = ∑ k ∈ D.K N, x N k ^ 2)
    (s : ℕ → (Fin d → ℤ) → ℝ) (hs0 : ∀ N k, 0 ≤ s N k) (A : ℕ → ℝ) (hA : ∀ N, ∀ k ∈ D.K N, |x N k| ≤ A N)
    (hA2 : Tendsto (fun N => A N ^ 2 / Dj N) atTop (𝓝 0)) (hDpos : ∀ᶠ N in atTop, 0 < Dj N)
    (hmassB : ∃ Bm, ∀ᶠ N in atTop, ∑ k ∈ D.K N, s N k ≤ Bm * Dj N)
    (hreg : ∀ ε > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r → (x N k - x N l) ^ 2 ≤ ε ^ 2 * s N k) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((x N k - x N l) ^ 2 / Dj N)) atTop (𝓝 0) := by
  classical
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  set a := 2 * π / D.L with ha_def
  have ha : 0 < a := by positivity
  set Mx : ℝ := (d : ℝ) + 1 with hMx_def
  have hMx0 : 0 ≤ Mx := by positivity
  obtain ⟨C, hC, h0, hh0, hh01, H⟩ := M.loc_bound Mx hMx0
  set q : (Fin d → ℤ) → ℝ := fun m => 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) * (1 + ‖freqPt D.L m‖) ^ (-Mx)
  have hq0 : ∀ m, 0 ≤ q m := fun m => by positivity
  obtain ⟨Z, hZ⟩ := lattice_bracket_sum_le (M := Mx) (by simp only [Mx]; linarith) ha
  have hqs : Summable q := by
    refine summable_of_sum_le hq0 (c := 2 * C ^ 2 * Z) fun S => ?_
    have : ∀ m ∈ S, q m ≤ 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) := fun m _ => by
      have h1 : (1 + ‖freqPt D.L m‖) ^ (-Mx) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (freqPt D.L m)]) (by linarith)
      have h3 : 0 ≤ 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) := by positivity
      exact mul_le_of_le_one_right h3 h1
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ S) (by positivity)
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  set E : ℕ → ℝ := fun N => 2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)
  have hE0 : ∀ N, 0 ≤ E N := fun N => by have := Real.rpow_nonneg (M.design.h_pos N).le Mx; positivity
  have hEt : Tendsto (fun N => 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hMx0).tendsto 0).comp M.design.h_tendsto
    rw [Real.zero_rpow (by simp only [Mx]; positivity)] at this
    simpa using this.const_mul (2 * C ^ 2 * (D.c * D.L + 1) ^ d)
  have hEle : ∀ N, D.h N ≤ 1 → (D.K N).card * E N ≤ 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx := by
    intro N hN1
    have := M.card_K_mul_le hN1
    have h1 : 0 ≤ D.h N ^ Mx := Real.rpow_nonneg (M.design.h_pos N).le _
    calc ((D.K N).card : ℝ) * E N
        = 2 * C ^ 2 * (((D.K N).card : ℝ) * D.h N ^ Mx) * D.h N ^ Mx := by simp only [E]; ring
      _ ≤ _ := by gcongr
  have hrq : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∀ l ∈ D.K N, rSq (D.S f N) (D.w N) k l ≤ q (l - k) + E N :=
    fun N hN k hk l hl => M.rSq_le_q_J H hN hk hl
  have hrS0 : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, 0 ≤ rSq (D.S f N) (D.w N) k l := by
    intro N k hk l hl
    unfold rSq
    have := M.positivity.var_pos N k hk
    have := M.positivity.var_pos N l hl
    positivity
  -- row and column sums
  have hrow : ∀ N k, ∑ l ∈ D.K N, (q (l - k) + E N) ≤ Q + (D.K N).card * E N := by
    intro N k
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    gcongr
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (fun x _ y _ hxy => by simpa using hxy)]
    exact sum_le_hasSum _ (fun m _ => hq0 m) hq
  -- the mass bound and the regressor bound
  obtain ⟨Bm, hBm⟩ := hmassB
  have hnn : ∀ N, 0 ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((x N k - x N l) ^ 2 / Dj N) := fun N =>
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => mul_nonneg (hrS0 N k hk l hl)
      (div_nonneg (sq_nonneg _) (by rw [hDj]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε0 := b / 32
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε0))
  set r := ∑ m ∈ s1, ‖freqPt D.L m‖
  have hR1 : ∀ m ∈ s1, ‖freqPt D.L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hm
  have htail : ∀ T : Finset (Fin d → ℤ), (∀ m ∈ T, r < ‖freqPt D.L m‖) → ∑ m ∈ T, q m < 2 * ε0 := by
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
  have hfar_row : ∀ N k, ∑ l ∈ D.K N, (if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0) ≤
      2 * ε0 + (D.K N).card * E N := by
    intro N k
    rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc' : (((D.K N).filter fun l => r < ‖freqPt D.L (l - k)‖).card : ℝ) ≤ (D.K N).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h1 := htail (((D.K N).filter fun l => r < ‖freqPt D.L (l - k)‖).image fun l => l - k) fun m hm => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hl).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    have := mul_le_mul_of_nonneg_right hc' (hE0 N)
    linarith
  have hfar_col : ∀ N l, ∑ k ∈ D.K N, (if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0) ≤
      2 * ε0 + (D.K N).card * E N := by
    intro N l
    rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc' : (((D.K N).filter fun k => r < ‖freqPt D.L (l - k)‖).card : ℝ) ≤ (D.K N).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h1 := htail (((D.K N).filter fun k => r < ‖freqPt D.L (l - k)‖).image fun k => l - k) fun m hm => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hk).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    have := mul_le_mul_of_nonneg_right hc' (hE0 N)
    linarith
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
  obtain ⟨ρ, Hr⟩ := hreg η hη r
  set ρ' := max ρ 0
  set Cb := (ρ' * D.L / π + 1) ^ d
  have hball : Tendsto (fun N => Cb * (4 * A N ^ 2) * (Q + 1) / Dj N) atTop (𝓝 0) := by
    have := (hA2.const_mul (Cb * 4 * (Q + 1)))
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    ring
  filter_upwards [M.h_eventually_le hh0, Hr, M.h_eventually_le one_pos,
    hEt.eventually (gt_mem_nhds (lt_min one_pos hε0)), hBm, hball.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < b / 4)), hDpos] with N hN0 hN1 hN11 hEN hBN hbN hDN
  set EK := ((D.K N).card : ℝ) * E N
  have hEK : EK < min 1 ε0 := lt_of_le_of_lt (hEle N hN11) hEN
  have hEK1 : EK ≤ 1 := hEK.le.trans (min_le_left _ _)
  have hEKe : EK ≤ ε0 := hEK.le.trans (min_le_right _ _)
  have hEK0 : 0 ≤ EK := mul_nonneg (by positivity) (hE0 N)
  -- the pointwise bound
  set F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0
  set g2 : (Fin d → ℤ) → ℝ := fun k => if ρ ≤ ‖freqPt D.L k‖ then η ^ 2 * s N k / Dj N
    else 0
  set g3 : (Fin d → ℤ) → ℝ := fun k => if ‖freqPt D.L k‖ < ρ then 4 * A N ^ 2 / Dj N else 0
  have hg2 : ∀ k, 0 ≤ g2 k := fun k => by
    simp only [g2]; split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hs0 N k)) hDN.le
    · exact le_rfl
  have hg3 : ∀ k, 0 ≤ g3 k := fun k => by simp only [g3]; split_ifs <;> positivity
  have hF0 : ∀ k l, 0 ≤ F k l := fun k l => by simp only [F]; split_ifs <;> linarith [hq0 (l - k), hE0 N]
  have hpt : ∀ k ∈ D.K N, ∀ l ∈ D.K N, rSq (D.S f N) (D.w N) k l * ((x N k - x N l) ^ 2 / Dj N) ≤
      F k l * (2 * x N k ^ 2 / Dj N) + F k l * (2 * x N l ^ 2 / Dj N) +
        (q (l - k) + E N) * g2 k + (q (l - k) + E N) * g3 k := by
    intro k hk l hl
    have hs0 := hrS0 N k hk l hl
    have hs := hrq N hN0 k hk l hl
    have hX0 : 0 ≤ (x N k - x N l) ^ 2 / Dj N := div_nonneg (sq_nonneg _) hDN.le
    have hqE : 0 ≤ q (l - k) + E N := add_nonneg (hq0 _) (hE0 N)
    have h2 := mul_nonneg hqE (hg2 k)
    have h3 := mul_nonneg hqE (hg3 k)
    by_cases hfar : r < ‖freqPt D.L (l - k)‖
    · have hFk : F k l = q (l - k) + E N := by simp only [F, hfar, ↓reduceIte]
      rw [hFk]
      have hsq : (x N k - x N l) ^ 2 / Dj N ≤ 2 * x N k ^ 2 / Dj N + 2 * x N l ^ 2 / Dj N := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x N k + x N l)]) hDN.le
      have := mul_le_mul hs hsq hX0 hqE
      nlinarith
    · have hFk : F k l = 0 := by simp only [F, hfar, ↓reduceIte]
      rw [hFk, zero_mul, zero_mul, zero_add, zero_add]
      push Not at hfar
      by_cases hk2 : ρ ≤ ‖freqPt D.L k‖
      · have hg : g2 k = η ^ 2 * s N k / Dj N := by simp only [g2, hk2, ↓reduceIte]
        have hsq : (x N k - x N l) ^ 2 ≤ η ^ 2 * s N k := hN1 k hk l hl hk2 hfar
        have hsq' : (x N k - x N l) ^ 2 / Dj N ≤ g2 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
      · push Not at hk2
        have hg : g3 k = 4 * A N ^ 2 / Dj N := by simp only [g3, hk2, ↓reduceIte]
        have hak := hA N k hk
        have hal := hA N l hl
        have hsq : (x N k - x N l) ^ 2 ≤ 4 * A N ^ 2 := by
          have : |x N k - x N l| ≤ 2 * A N := (abs_sub _ _).trans (by linarith)
          nlinarith [abs_nonneg (x N k - x N l), sq_abs (x N k - x N l)]
        have hsq' : (x N k - x N l) ^ 2 / Dj N ≤ g3 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
  have hS := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hpt k hk l hl
  simp only [Finset.sum_add_distrib] at hS
  -- the four sums
  have hmass : ∑ k ∈ D.K N, x N k ^ 2 / Dj N = 1 := by
    rw [← Finset.sum_div, ← hDj]; exact div_self hDN.ne'
  have s1b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, F k l * (2 * x N k ^ 2 / Dj N) ≤ 2 * (2 * ε0 + EK) := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, F k l) * (2 * x N k ^ 2 / Dj N) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (2 * ε0 + EK) * (2 * x N k ^ 2 / Dj N) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfar_row N k) (by positivity)
      _ = 2 * (2 * ε0 + EK) * ∑ k ∈ D.K N, x N k ^ 2 / Dj N := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s2b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, F k l * (2 * x N l ^ 2 / Dj N) ≤ 2 * (2 * ε0 + EK) := by
    rw [Finset.sum_comm]
    calc _ = ∑ l ∈ D.K N, (∑ k ∈ D.K N, F k l) * (2 * x N l ^ 2 / Dj N) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ l ∈ D.K N, (2 * ε0 + EK) * (2 * x N l ^ 2 / Dj N) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hfar_col N l) (by positivity)
      _ = 2 * (2 * ε0 + EK) * ∑ l ∈ D.K N, x N l ^ 2 / Dj N := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s3b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, (q (l - k) + E N) * g2 k ≤ η * (Bm' * (Q + 1)) := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, (q (l - k) + E N)) * g2 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (Q + 1) * (η ^ 2 * s N k / Dj N) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul ((hrow N k).trans (add_le_add (le_refl Q) hEK1)) ?_ (hg2 k)
            (by positivity)
          simp only [g2]; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (sq_nonneg _) (hs0 N k)) hDN.le
      _ = (Q + 1) * η ^ 2 / Dj N * ∑ k ∈ D.K N, s N k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Q + 1) * η ^ 2 / Dj N * (Bm' * Dj N) :=
          mul_le_mul_of_nonneg_left (hBN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDN.le))
            (by positivity)
      _ = η ^ 2 * (Bm' * (Q + 1)) := by field_simp
      _ ≤ η * (Bm' * (Q + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
  have s4b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, (q (l - k) + E N) * g3 k ≤ Cb * (4 * A N ^ 2) * (Q + 1) / Dj N := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, (q (l - k) + E N)) * g3 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (Q + 1) * g3 k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right ((hrow N k).trans (add_le_add (le_refl Q) hEK1)) (hg3 k)
      _ = (Q + 1) * ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), 4 * A N ^ 2 / Dj N := by
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ = (Q + 1) * ((((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) * (4 * A N ^ 2 / Dj N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q + 1) * (Cb * (4 * A N ^ 2 / Dj N)) := by
          have hcard : (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) ≤ Cb :=
            TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
              ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
          have h4 : 0 ≤ 4 * A N ^ 2 / Dj N := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard h4) (by positivity)
      _ = _ := by ring
  have h12 : 4 * (2 * ε0 + EK) ≤ 12 * ε0 := by linarith
  have hε0b : 12 * ε0 = 3 * b / 8 := by simp only [ε0]; ring
  calc _ ≤ _ := hS
    _ ≤ 2 * (2 * ε0 + EK) + 2 * (2 * ε0 + EK) + η * (Bm' * (Q + 1)) + Cb * (4 * A N ^ 2) * (Q + 1) / Dj N := by
        gcongr
    _ < b := by linarith


end Microergodic.GridModelPaper
