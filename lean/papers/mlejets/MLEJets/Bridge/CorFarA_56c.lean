import MLEJets.Bridge.CorFarBC_56c
import MLEJets.Bridge.FarSparse_56c
import MLEJets.Bridge.FarSparseMem_56n
import GaussianLean.Lattice.GridDesignCard

/-!
# `cor:far`(a): grids

Data on `G_h = hℤ^d ∩ D`, `D` bounded with nonempty interior, no noise; `L = log(1/h)`; band condition eq:far-bandgrid (`BandGrid`);
`C₀ ≥ 1`. `cor_far_a_56c`: `N = CL^{(2d+3)q}`, `κ = nL^{-2d-2}`, bound for all `t ≥ 0` and all small `h`, and the consequences as
`h → 0+`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid
  Metric Filter Topology MLEJets.FarBlocks
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **eq:far-bandgrid**, `B_h = {π/(4h) ≤ |ω| ≤ π/(2h)}`, `f_{p,h}` the folded density. -/
def BandGrid {q : ℕ} (iβ : Fin q) (P : Set (Fin q → ℝ)) (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (p₀ : Fin q → ℝ) :
    Prop :=
  ∃ cb > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ p ∈ P, 1 / Real.log (1 / h) ≤ |p iβ - p₀ iβ| → ∀ a : ℝ,
    cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤
      h ^ d * ∫ ω in closedAnnulus (π / (4 * h)) (π / (2 * h)),
        min ((Real.log (foldEu h (f p) ω / foldEu h (f p₀) ω) - a) ^ 2) 1

/-! ### Elementary facts -/

lemma tendsto_logInv : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] 0) atTop := by
  have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  exact this.congr fun h => by simp

lemma exp_logInv {h : ℝ} (hh : 0 < h) : exp (Real.log (1 / h)) = 1 / h := Real.exp_log (by positivity)

lemma ClassGb.mono {b c C c' C' : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ClassGb b c C g) (hc : c' ≤ c) (hC : C ≤ C') :
    ClassGb b c' C' g :=
  ⟨hg.even, hg.cont, fun ω => (mul_le_mul_of_nonneg_right hc (by positivity)).trans (hg.lower ω),
    fun ω => (hg.upper ω).trans (mul_le_mul_of_nonneg_right hC (by positivity)), hg.c1,
    fun ω h => (hg.grad ω h).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

lemma ClassGb.foldEu_pos {b c C : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ClassGb b c C g) (hc : 0 < c) (hC : 0 < C)
    (hb : (d : ℝ) / 2 < b) {h : ℝ} (hh : 0 < h) (ω : EuclideanSpace ℝ (Fin d)) : 0 < foldEu h g ω := by
  obtain ⟨h1, h2, h3, -⟩ := hg.inFarClass hc hC hb le_rfl
  exact foldSum_pos (by positivity) h2 h3 h1 hh _

/-- Grids of an open set contain at least `ch^{-d}` points. -/
lemma grid_card_lower {D : Set (EuclideanSpace ℝ (Fin d))} (hD : (interior D).Nonempty) :
    ∃ cn > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), IsGrid D h t →
      cn * (1 / h) ^ d ≤ n := by
  obtain ⟨c₀, hc₀⟩ := hD
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior c₀ hc₀
  have hsd : 0 < √(d : ℝ) + 1 := by positivity
  set a := ε / (√(d : ℝ) + 1) / 2
  have ha : 0 < a := by positivity
  refine ⟨a ^ d, by positivity, a, ha, fun h hh hha n t ⟨m, hm, ht, hD⟩ => ?_⟩
  set N := ⌈a / h⌉₊
  have hN : a / h ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < a / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : 1 ≤ a / h := (one_le_div hh).2 hha
  -- the lattice points
  set z : (Fin d → Fin N) → Fin d → ℤ := fun k i => ⌊c₀ i / h⌋ + (k i : ℤ)
  have hz : ∀ k, h • zE (z k) ∈ D := by
    intro k
    refine interior_subset (hb ?_)
    rw [mem_ball, dist_eq_norm]
    have hco : ∀ i, |(h • zE (z k) - c₀) i| ≤ 2 * a := by
      intro i
      have e : (h • zE (z k) - c₀) i = h * ((⌊c₀ i / h⌋ : ℝ) + (k i : ℕ)) - c₀ i := by simp [zE, z]
      have h2 := Int.floor_le (c₀ i / h)
      have h3 := Int.lt_floor_add_one (c₀ i / h)
      have h4 : ((k i : ℕ) : ℝ) ≤ N - 1 := by
        have h5 : (k i : ℕ) + 1 ≤ N := (k i).2
        have : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h5
        linarith
      have h5 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
      have e2 : c₀ i = h * (c₀ i / h) := by field_simp
      have e3 : a = h * (a / h) := by field_simp
      rw [e, abs_le]
      constructor
      · have : h * (c₀ i / h) - h ≤ h * ((⌊c₀ i / h⌋ : ℝ) + (k i : ℕ)) := by nlinarith
        linarith
      · have : h * ((⌊c₀ i / h⌋ : ℝ) + (k i : ℕ)) ≤ h * (c₀ i / h + a / h) :=
          mul_le_mul_of_nonneg_left (by linarith) hh.le
        rw [mul_add] at this
        linarith
    have h6 : ‖h • zE (z k) - c₀‖ ≤ √(d : ℝ) * (2 * a) := by
      rw [EuclideanSpace.norm_eq]
      calc _ ≤ √(∑ _i : Fin d, (2 * a) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
            exact pow_le_pow_left₀ (norm_nonneg _) (hco i) 2
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
              Real.sqrt_sq (by positivity)]
    refine h6.trans_lt ?_
    have e : (√(d : ℝ) + 1) * (2 * a) = ε := by simp only [a]; field_simp
    nlinarith
  have hzr : ∀ k, ∃ j, m j = z k := fun k => (hD (z k)).1 (hz k)
  choose φ hφ using hzr
  have hinj : Function.Injective φ := by
    intro k k' e
    have h2 : z k = z k' := by rw [← hφ, ← hφ, e]
    funext i
    have := congrFun h2 i
    simp only [z, add_right_inj] at this
    exact Fin.ext (by exact_mod_cast this)
  have h7 := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h7
  calc a ^ d * (1 / h) ^ d = (a / h) ^ d := by rw [← mul_pow]; congr 1; ring
    _ ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hN d
    _ ≤ n := by exact_mod_cast h7

/-- Grids of a bounded set contain at most `Ch^{-d}` points. -/
lemma grid_card_upper {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) :
    ∃ Cn > (0 : ℝ), ∀ h, 0 < h → h ≤ 1 → ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), IsGrid D h t →
      (n : ℝ) ≤ Cn * (1 / h) ^ d := by
  obtain ⟨R, hR⟩ := hD.exists_norm_le
  refine ⟨(2 * max R 0 + 3) ^ d, by positivity, fun h hh h1 n t ⟨m, hm, ht, hD⟩ => ?_⟩
  refine (card_le_of_grid_abs_le' hh h1 (le_max_right R 0) m hm fun i j => ?_).trans (le_of_eq ?_)
  · have h2 := hR _ ((hD (m i)).2 ⟨i, rfl⟩)
    refine le_trans (le_trans (le_of_eq ?_) (PiLp.norm_apply_le (h • zE (m i)) j)) (h2.trans (le_max_left _ _))
    simp [zE]
  · rw [one_div, inv_pow]; rfl

/-! ### (FR3) on grids -/

/-- **(FR3) on grids**, with the lower bound for `m`. -/
lemma grid_sep (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) (hband : BandGrid iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {Lχ : ℝ} (hLχ : 0 < Lχ) :
    ∃ m₀ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, let L := Real.log (1 / h)
      m₀ * ((1 / h) ^ d / L ^ (2 * d)) ≤ 2 * ((KG d Lχ ⌈L ^ 2⌉₊ h).card : ℝ) ∧
      ∀ Q ∈ P, C₀ / L ≤ |Q iβ - p₀ iβ| → c₀ * (2 * ((KG d Lχ ⌈L ^ 2⌉₊ h).card : ℝ)) / L ^ 2 ≤
        ∑ k ∈ KG d Lχ ⌈L ^ 2⌉₊ h, min (Real.log (foldEu h (f Q) k / foldEu h (f p₀) k) ^ 2) 1 := by
  have hc2 : 0 < c * exp (-1) := by positivity
  have hC2 : 0 < C * exp 1 + (C + 1) := by positivity
  obtain ⟨C₁, cm, Cm, c', C', Lg, r, hC₁, hcm, -, hc', hC', hLg, hr, H⟩ :=
    far_sep_grid_band (d := d) (by omega) (A := (C * exp 1 + (C + 1)) * max 1 √d) (by positivity)
  obtain ⟨cb, hcb, h₀, hh₀, hband⟩ := hband
  set as := 4 * π / Lχ
  have has : 0 < as := by positivity
  set η₁ := min (min (π / (2 * C₁)) (2 * r / (√(d : ℝ) + 1)))
    (min (1 / (Lg * √(d : ℝ) + 1)) ((2 / π) ^ d * cb / 2 / (C' * (2 / π + 4 * Lg) + 1)))
  have hη₁ : 0 < η₁ := by positivity
  refine ⟨cm * (π / 2 / as) ^ d, by positivity, c' * (2 / π) ^ d * cb / 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logInv.eventually_ge_atTop 1,
    tendsto_logInv.eventually (ev_rpow_exp 4 (ε := η₁ / as) (by positivity)),
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iic_mem_nhds (lt_min hh₀ (by positivity : (0 : ℝ) < π / 2)))]
    with h hh hL1 hsm hhle
  have hh0 : 0 < h := hh
  have hhle : h ≤ min h₀ (π / 2) := hhle
  intro L
  have hL1 : 1 ≤ L := hL1
  have hL0 : 0 < L := by linarith
  have ehL : exp (-L) = h := by rw [Real.exp_neg, exp_logInv hh0]; field_simp
  have hsm : L ^ 4 * h ≤ η₁ / as := by
    have : L ^ (4 : ℝ) * exp (-L) ≤ η₁ / as := hsm
    rw [ehL] at this
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  set s := 2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ
  have hR1 : (0 : ℝ) < (⌈L ^ 2⌉₊ : ℕ) := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hs0 : 0 < s := by positivity
  have hsu : s ≤ as * L ^ 2 := by
    have : ((⌈L ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L ^ 2); linarith
    calc s ≤ 2 * π * (2 * L ^ 2) / Lχ := by simp only [s]; gcongr
      _ = _ := by simp only [as]; ring
  obtain ⟨z, hz⟩ : ∃ z, z = h * s := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzη : z * L ^ 2 ≤ η₁ := by
    rw [le_div_iff₀ has] at hsm
    calc z * L ^ 2 ≤ h * (as * L ^ 2) * L ^ 2 := by rw [hz]; gcongr
      _ = L ^ 4 * h * as := by ring
      _ ≤ _ := hsm
  have hz1 : z ≤ η₁ := le_trans (le_mul_of_one_le_right hz0.le hL2) hzη
  have g1 : z ≤ π / (2 * C₁) := hz1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : z ≤ 2 * r / (√(d : ℝ) + 1) := hz1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : z ≤ 1 / (Lg * √(d : ℝ) + 1) := hz1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g4 : z * L ^ 2 ≤ (2 / π) ^ d * cb / 2 / (C' * (2 / π + 4 * Lg) + 1) :=
    hzη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsz : s = z / h := by rw [hz]; field_simp
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)] at g1 g2 g3 g4
  obtain ⟨k1, -, k3⟩ := H (lexHalf d) (e0 (by omega)) (halfSpaceLike_lex (by omega)) h s hh0 (hhle.trans (min_le_right _ _)) hs0
    (by
      rw [hsz, div_div, div_le_div_iff₀ hh0 (by positivity)]
      calc _ = z * (2 * C₁) * h := by ring
        _ ≤ π * h := mul_le_mul_of_nonneg_right g1 hh0.le)
    (by
      rw [hsz, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) hh0]
      have : √(d : ℝ) * z ≤ r * 2 := by nlinarith
      calc _ ≤ r * 2 * h := mul_le_mul_of_nonneg_right this hh0.le
        _ = _ := by ring)
    (by
      have e : Lg * h * (√(d : ℝ) * s / 2) = z * (Lg * √(d : ℝ)) / 2 := by rw [hz]; ring
      rw [e]; nlinarith)
  have hcard : (KG d Lχ ⌈L ^ 2⌉₊ h).card = (bandIdx d s (π / (2 * h)) (lexHalf d)).card :=
    Finset.card_image_of_injective _ (lcPt_injective hs0.ne')
  have hX : 0 < (1 / h) ^ d := by positivity
  rw [hcard]
  constructor
  · refine le_trans (le_of_eq ?_) (le_trans (?_ : cm * (π / (2 * h)) ^ d / (as * L ^ 2) ^ d ≤ _) k1)
    · rw [mul_pow, ← pow_mul, div_pow (π / 2), show π / (2 * h) = π / 2 * (1 / h) by ring, mul_pow]
      field_simp
    · gcongr
  · intro Q hQ hfar
    have hfar1 : 1 / L ≤ |Q iβ - p₀ iβ| := le_trans (by gcongr) hfar
    have hβQ := S.range Q (hPP hQ)
    have hβ0 := S.range p₀ (hPP hp₀)
    have hβl := S.βlo_gt
    have hb := hband h hh0 (hhle.trans (min_le_left _ _)) Q hQ hfar1 0
    simp only [sub_zero] at hb
    have hbL : 1 / L ^ 2 ≤ min ((Q iβ - p₀ iβ) ^ 2) 1 := by
      refine le_min ?_ ((div_le_one (by positivity)).2 hL2)
      have := pow_le_pow_left₀ (by positivity) hfar1 2
      rwa [sq_abs, _root_.one_div_pow] at this
    have k4 := k3 _ _ (2 * Q iβ) (2 * p₀ iβ) cb (min ((Q iβ - p₀ iβ) ^ 2) 1) (fun η => f Q (WithLp.toLp 2 η))
      (fun η => f p₀ (WithLp.toLp 2 η)) (by positivity)
      ((S.classGb hc hC (hPP hQ)).inFarClass hc2 hC2 (by linarith) hβQ.2)
      ((S.classGb hc hC (hPP hp₀)).inFarClass hc2 hC2 (by linarith) hβ0.2) hb (by
        have e : C' * (s / (π / (2 * h)) + 4 * (Lg * h) * s) = z * (C' * (2 / π + 4 * Lg)) := by
          rw [hz]; field_simp
        rw [e]
        have h7 : z * L ^ 2 * (C' * (2 / π + 4 * Lg)) ≤ (2 / π) ^ d * cb / 2 := by
          have : 0 ≤ z * L ^ 2 := by positivity
          linarith
        calc _ = z * L ^ 2 * (C' * (2 / π + 4 * Lg)) * (1 / L ^ 2) := by field_simp
          _ ≤ (2 / π) ^ d * cb / 2 * (1 / L ^ 2) := mul_le_mul_of_nonneg_right h7 (by positivity)
          _ ≤ (2 / π) ^ d * cb / 2 * min ((Q iβ - p₀ iβ) ^ 2) 1 := mul_le_mul_of_nonneg_left hbL (by positivity)
          _ = _ := by ring)
    have e5 : ∑ k ∈ KG d Lχ ⌈L ^ 2⌉₊ h, min (Real.log (foldEu h (f Q) k / foldEu h (f p₀) k) ^ 2) 1 =
        ∑ m ∈ bandIdx d s (π / (2 * h)) (lexHalf d),
          min (Real.log (foldEu h (f Q) (lcPt d s m) / foldEu h (f p₀) (lcPt d s m)) ^ 2) 1 :=
      Finset.sum_image fun _ _ _ _ e => lcPt_injective hs0.ne' e
    rw [e5]
    refine le_trans ?_ k4
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hbL (mul_nonneg (by positivity) (mul_nonneg two_pos.le (Nat.cast_nonneg _)))

/-! ### The budget -/

lemma CA_pos' : 0 < CA := by unfold CA; norm_num

lemma grid_final (hd : 1 ≤ d) {m₀ c₀ Cn C' Ce nn m L ε X ρ cs : ℝ} (hm₀ : 0 < m₀) (hc₀ : 0 < c₀) (hCn : 0 < Cn) (hC' : 0 < C')
    (hcs : cs = cA * c₀ * m₀ / (2 * Cn * C')) (hL1 : 1 ≤ L) (hX : 0 < X) (hn0 : 0 ≤ nn) (hn : nn ≤ Cn * X)
    (hm : m₀ * (X / L ^ (2 * d)) ≤ m) (hρ : ρ = cs / L ^ (2 * d + 3)) (hε0 : 0 ≤ ε) (hε : ε ≤ Ce / L ^ 2)
    (e1 : 8 * C' * cs / c₀ ≤ L) (e2 : 8 * CA * Ce ^ 2 / (cA * c₀) ≤ L) :
    nn * (C' * ρ * L) / 4 + cA * m * (C' * ρ * L) + CA * m * (ε + 0) ^ 2 ≤ cA * c₀ * m / L ^ 2 / 2 ∧
      cA * c₀ * m₀ / (2 * Cn) * (nn / L ^ (2 * d + 2)) ≤ cA * c₀ * m / L ^ 2 / 2 := by
  have hcA : 0 < cA := cA_pos
  have hCA : 0 < CA := CA_pos'
  have hL0 : 0 < L := by linarith
  have hcs0 : 0 < cs := by rw [hcs]; positivity
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hLL : L ≤ L ^ 2 := by nlinarith
  have k1 : m₀ * (nn / L ^ (2 * d + 2)) ≤ Cn * (m / L ^ 2) := by
    calc m₀ * (nn / L ^ (2 * d + 2)) ≤ m₀ * (Cn * X / L ^ (2 * d + 2)) := by gcongr
      _ = Cn * (m₀ * (X / L ^ (2 * d)) / L ^ 2) := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr
  have eδ : C' * ρ * L = C' * cs / L ^ (2 * d + 2) := by
    rw [hρ, show 2 * d + 3 = (2 * d + 2) + 1 by ring, pow_succ]; field_simp
  have k2 : cA * c₀ * m₀ / (2 * Cn) * (nn / L ^ (2 * d + 2)) ≤ cA * c₀ * m / L ^ 2 / 2 := by
    calc _ = cA * c₀ / (2 * Cn) * (m₀ * (nn / L ^ (2 * d + 2))) := by ring
      _ ≤ cA * c₀ / (2 * Cn) * (Cn * (m / L ^ 2)) := by gcongr
      _ = _ := by field_simp
  refine ⟨?_, k2⟩
  have j1 : nn * (C' * ρ * L) / 4 ≤ cA * c₀ * m / L ^ 2 / 8 := by
    calc _ = (cA * c₀ * m₀ / (2 * Cn) * (nn / L ^ (2 * d + 2))) / 4 := by rw [eδ, hcs]; field_simp
      _ ≤ (cA * c₀ * m / L ^ 2 / 2) / 4 := by gcongr
      _ = _ := by ring
  have j2 : cA * m * (C' * ρ * L) ≤ cA * c₀ * m / L ^ 2 / 8 := by
    rw [div_le_iff₀ hc₀] at e1
    have h4 : L ^ 4 ≤ L ^ (2 * d + 2) := pow_le_pow_right₀ hL1 (by omega)
    calc _ ≤ cA * m * (C' * cs / L ^ 4) := by rw [eδ]; gcongr
      _ = cA * m * (8 * C' * cs) / L ^ 4 / 8 := by ring
      _ ≤ cA * m * (L ^ 2 * c₀) / L ^ 4 / 8 := by
          have := e1.trans (mul_le_mul_of_nonneg_right hLL hc₀.le)
          gcongr ?_ * ?_ / _ / _
      _ = _ := by field_simp
  have j3 : CA * m * (ε + 0) ^ 2 ≤ cA * c₀ * m / L ^ 2 / 8 := by
    rw [div_le_iff₀ (by positivity)] at e2
    calc _ ≤ CA * m * (Ce / L ^ 2) ^ 2 := by rw [add_zero]; gcongr
      _ = m * (8 * CA * Ce ^ 2) / L ^ 4 / 8 := by field_simp
      _ ≤ m * (L ^ 2 * (cA * c₀)) / L ^ 4 / 8 := by
          have := e2.trans (mul_le_mul_of_nonneg_right hLL (by positivity : 0 ≤ cA * c₀))
          gcongr ?_ * ?_ / _ / _
      _ = _ := by field_simp
  have j4 : 0 ≤ cA * c₀ * m / L ^ 2 := by positivity
  linarith

/-! ### One `h` -/

/-- `prop:far` on the grid at one `h`. -/
lemma far_a_one {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective t) {A : Set (Fin q → ℝ)} (hA : A ⊆ P) (s : Finset (Fin q → ℝ)) (hs1 : ∀ Q ∈ s, Q ∈ A) {ρ : ℝ}
    (hs2 : A ⊆ ⋃ Q ∈ s, cube Q ρ) {h δ ε c₀ L : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (hI : ∀ Q ∈ s, ∀ p ∈ cube Q ρ, (SigP none f t p - SigBr none f t Q (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
      (SigBr none f t Q (C4 q C * ρ) ρ - SigP none f t p).PosSemidef)
    (hII1 : ∀ Q ∈ s, ∀ ω, |Real.log (foldEu h (br f Q (C4 q C * ρ)) ω) - Real.log (foldEu h (f Q) ω)| ≤ δ)
    (hII2 : ∀ Q ∈ s, (exp δ • SigBr none f t Q (-(C4 q C * ρ)) (-ρ) - SigBr none f t Q (C4 q C * ρ) ρ).PosSemidef ∧
      (SigBr none f t Q (-(C4 q C * ρ)) (-ρ)).PosDef ∧ (SigBr none f t Q (C4 q C * ρ) ρ).PosDef)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < kapG χ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (W : Matrix (K ⊕ K) (Fin n) ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    (hbr : ∀ Q ∈ s, ∀ ω, 0 < foldEu h (br f Q (C4 q C * ρ)) ω)
    (hN₀ : ‖nrmW (nomOn (fun k => kapG χ * foldEu h (f p₀) k) K) W (specCov volume t (f p₀)) - 1‖ ≤ ε)
    (hN : ∀ Q ∈ s, ‖nrmW (nomOn (fun k => kapG χ * foldEu h (br f Q (C4 q C * ρ)) k) K) W
      (specCov volume t (br f Q (C4 q C * ρ))) - 1‖ ≤ ε)
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (Real.log (foldEu h (f Q) k / foldEu h (f p₀) k) ^ 2) 1) (u : ℝ) :
    lawG (SigP none f t p₀) (supEv (SigP none f t) p₀ A u) ≤ ENNReal.ofReal (s.card * exp (u / 2 + n * δ / 4 +
      cA * (2 * K.card) * δ + CA * (2 * K.card) * (ε + 0) ^ 2 - cA * c₀ * (2 * K.card) / L ^ 2)) := by
  have hβl := S.βlo_gt
  have hc2 : 0 < c * exp (-1) := by positivity
  have hC2 : 0 < C * exp 1 + (C + 1) := by positivity
  have hFp : ∀ p ∈ P, ∀ ω, 0 < foldEu h (f p) ω := fun p hp ω =>
    (S.classGb hc hC (hPP hp)).foldEu_pos hc2 hC2 (by linarith [(S.range p (hPP hp)).1]) hh ω
  have hpd : ∀ p ∈ P, (SigP none f t p).PosDef := fun p hp => by
    have := specCov_posDef hinj (S.integrable hc hC (hPP hp)) (S.pos hc (hPP hp))
    unfold SigP; simpa [nvar] using this
  exact far_main_one (Sig := SigP none f t) (p₀ := p₀) (P := P) (A := A) hA hp₀ hpd s (fun Q => cube Q ρ) hs2
    (Sm := fun Q => SigBr none f t Q (-(C4 q C * ρ)) (-ρ)) (Ssig := fun Q => specCov volume t (br f Q (C4 q C * ρ)))
    (sQ := fun Q => sBr none Q ρ) (S₀sig := specCov volume t (f p₀)) (s₀ := nvar none p₀) rfl le_rfl
    (fun Q hQ => le_rfl) (fun Q hQ => by
      show (_)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, specCov_symm]) (fun Q hQ => (hII2 Q hQ).2.1)
    (δ := δ) (δ' := δ) (ε := ε) (ε' := 0) (c₀ := c₀) (L := L) hδ hε0 le_rfl (by linarith)
    (fun Q hQ p hp _ => (hI Q hQ p hp).1) (fun Q hQ p hp _ => (hI Q hQ p hp).2) (fun Q hQ => (hII2 Q hQ).1)
    (fun Q hQ => (hII2 Q hQ).2.2) K W (D₀ := fun k => kapG χ * foldEu h (f p₀) k)
    (DQ := fun Q k => kapG χ * foldEu h (br f Q (C4 q C * ρ)) k)
    (fun k => mul_pos hκ (hFp p₀ hp₀ k)) (fun Q hQ k => mul_pos hκ (hbr Q hQ k)) hN₀ hN
    (le_of_eq (zero_mul _)) (fun Q hQ => le_of_eq (zero_mul _))
    (fun Q k => Real.log (foldEu h (f Q) k / foldEu h (f p₀) k)) (fun Q hQ k hk => by
      have p1 := hFp Q (hA (hs1 Q hQ)) k
      have p2 := hFp p₀ hp₀ k
      have p3 := hbr Q hQ k
      rw [mul_div_mul_left _ _ hκ.ne', Real.log_div p3.ne' p2.ne', Real.log_div p1.ne' p2.ne', sub_sub_sub_cancel_right]
      exact hII1 Q hQ k) hsep u

/-! ### (FR2) on grids -/

/-- (FR2) at one `h`, on all grids of mesh `h`, with error `Ce/L²`, `R = ⌈L²⌉`. -/
def FR2G (βlo βhi c C : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ Ce h L : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), IsGrid D h t → ∀ g, ClassGh d βlo βhi c C g →
    ‖nrmW (nomOn (fun k => kapG χ * foldEu h g k) (KG d Lχ ⌈L ^ 2⌉₊ h)) (statG χ h (KG d Lχ ⌈L ^ 2⌉₊ h) t)
      (specCov volume t g) - 1‖ ≤ Ce / L ^ 2

lemma grid_fr2 (hd : 1 ≤ d) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hhi : βlo ≤ βhi) {D : Set (EuclideanSpace ℝ (Fin d))} {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (hχD : tsupport χ ⊆ interior D) {Lχ : ℝ} (hL : 0 < Lχ) :
    ∃ Ce ≥ (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, FR2G βlo βhi c C D χ Lχ Ce h (Real.log (1 / h)) := by
  obtain ⟨-, ⟨C', hC', H⟩, -⟩ := lem_far_sparse_paper_56c hd hc hC hβ hhi hχ hne hχD hL
  obtain ⟨CM, hCM, h₀, hh₀, H⟩ := H 2
  refine ⟨CM * 2 + C', by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logInv.eventually_ge_atTop 1,
    tendsto_logInv.eventually (ev_rpow_exp 2 (ε := 1) one_pos),
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iic_mem_nhds hh₀)] with h hh hL1 hsm hhle
  have hh0 : 0 < h := hh
  generalize hLe : Real.log (1 / h) = L at *
  intro n t ht g hg
  have hL0 : 0 < L := by linarith
  have ehL : exp (-L) = h := by rw [← hLe, Real.exp_neg, exp_logInv hh0]; field_simp
  have hsm : h ≤ 1 / L ^ 2 := by
    have : L ^ (2 : ℝ) * exp (-L) ≤ 1 := hsm
    rw [ehL, Real.rpow_two] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hh1 : h ≤ 1 := hsm.trans ((div_le_one (by positivity)).2 hL2)
  have hR : L ^ 2 ≤ (⌈L ^ 2⌉₊ : ℕ) := Nat.le_ceil _
  have hR1 : 1 ≤ ⌈L ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine (H h hh0 hhle _ hR1 n t ht g hg).trans ?_
  have a1 : ((⌈L ^ 2⌉₊ : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 / L ^ 2 := by
    have hR0 : (0 : ℝ) < (⌈L ^ 2⌉₊ : ℕ) := by linarith
    rw [Real.rpow_neg hR0.le, Real.rpow_two, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have a2 : h ^ (2 : ℝ) ≤ 1 / L ^ 2 := by
    rw [Real.rpow_two]; nlinarith
  calc _ ≤ CM * (1 / L ^ 2 + 1 / L ^ 2) + C' * (1 / L ^ 2) := by gcongr
    _ = _ := by ring

/-- Consequences from the bound, along any filter: `κ ≥ L²`, `N ≤ e^{BL}`, `L → ∞`. -/
lemma consequences_gen {I : Type*} {l : Filter I} {q : ℕ} (n : I → ℕ)
    (Sig : ∀ i, (Fin q → ℝ) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {p₀ : Fin q → ℝ} {P : Set (Fin q → ℝ)} (A : I → Set (Fin q → ℝ)) (hp₀ : p₀ ∈ P)
    (hpd : ∀ᶠ i in l, (Sig i p₀).PosDef) {L N κ : I → ℝ} (hL : Tendsto L l atTop) {B c : ℝ} (hc : 0 < c)
    (hκ : ∀ᶠ i in l, L i ^ 2 ≤ κ i) (hN0 : ∀ᶠ i in l, 0 ≤ N i) (hN : ∀ᶠ i in l, N i ≤ exp (B * L i))
    (H : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t →
      lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) t) ≤ ENNReal.ofReal (N i * exp (t / 2 - c * κ i))) :
    FarConsequences l n Sig p₀ P A κ c := by
  have hL2 : Tendsto (fun i => L i ^ 2) l atTop := (tendsto_pow_atTop (by norm_num)).comp hL
  have hκt : Tendsto κ l atTop := tendsto_atTop_mono' l hκ hL2
  refine far_consequences n Sig A hp₀ hpd hc hκt ?_ H
  have hlim : Tendsto (fun i => exp (-(L i))) l (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hL
  refine squeeze_zero' (by filter_upwards [hN0] with i h; positivity) ?_ hlim
  filter_upwards [hN, hκ, hL.eventually_ge_atTop (max 1 (2 * (|B| + 1) / c))] with i h1 h2 h3
  have h4 : 1 ≤ L i := (le_max_left _ _).trans h3
  have h5 : 2 * (|B| + 1) / c ≤ L i := (le_max_right _ _).trans h3
  rw [div_le_iff₀ hc] at h5
  calc _ ≤ exp (B * L i) * exp (-(c * κ i / 2)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (B * L i - c * κ i / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by
      have h6 := le_abs_self B
      have h7 : c * L i ^ 2 ≤ c * κ i := mul_le_mul_of_nonneg_left h2 hc.le
      have h8 : (|B| + 1) * 2 * L i ≤ (L i * c) * L i := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h9 : B * L i ≤ |B| * L i := mul_le_mul_of_nonneg_right h6 (by linarith)
      nlinarith)

/-! ### The corollary on grids -/

set_option maxHeartbeats 1000000 in
/-- **`cor:far`(a): grids** `G_h = hℤ^d ∩ D`, `D` bounded with nonempty interior, no noise, `L = log(1/h)`. -/
theorem cor_far_a_56c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) (hband : BandGrid iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    {n : ℝ → ℕ} {t : ∀ h, Fin (n h) → EuclideanSpace ℝ (Fin d)} (ht : ∀ᶠ h in 𝓝[>] 0, IsGrid D h (t h)) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ),
      let L : ℝ → ℝ := fun h => Real.log (1 / h)
      let κ : ℝ → ℝ := fun h => n h / L h ^ (2 * d + 2)
      (∀ᶠ h in 𝓝[>] 0, ∀ u : ℝ, 0 ≤ u →
        lawG (SigP none f (t h) p₀) (supEv (SigP none f (t h)) p₀ (Pfar iβ P p₀ C₀ (L h)) u) ≤
          ENNReal.ofReal (CN * L h ^ ((2 * d + 3) * q) * exp (u / 2 - cκ * κ h))) ∧
      FarConsequences (𝓝[>] 0) n (fun h => SigP none f (t h)) p₀ P (fun h => Pfar iβ P p₀ C₀ (L h)) κ cκ := by
  haveI : NeZero d := ⟨by omega⟩
  have hβ := S.βlo_gt
  have hr0 := S.range p₀ (hPP hp₀)
  have hlh : βlo ≤ βhi := hr0.1.trans hr0.2
  have hbml : (d : ℝ) / 2 < bMin d βlo := by unfold bMin; linarith
  obtain ⟨c₀, r, hr, hball, χ, hχ, hne, hsupp, hχ0⟩ := exists_ball_taper isOpen_interior hDi
  have hχD : tsupport χ ⊆ interior D := by
    refine subset_trans (closure_minimal (fun y hy => ?_) isClosed_closedBall) hball
    by_contra h; exact hy (hχ0 y h)
  have hLχ : (0 : ℝ) < 1 := one_pos
  have hκG : 0 < kapG χ := by
    have h1 : twoKappa χ / 2 = kapG χ := rfl
    have := twoKappa_pos hχ hne
    rw [← h1]; positivity
  -- constants
  obtain ⟨cn, hcn, hn1, hhn1, Hn1⟩ := grid_card_lower hDi
  obtain ⟨Cn, hCn, Hn2⟩ := grid_card_upper hDb
  obtain ⟨m₀, hm₀, cs0, hcs0, Hsep⟩ := grid_sep hd S hc hC hPP hp₀ hband hC₀ hLχ
  obtain ⟨ρa, hρa, _, _, _, _, HI⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρb, hρb, C', hC', HII⟩ := far_brackets_ii_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρm, hρm, c₁, hc₁, C₁, hC₁, Hm⟩ := RevM_mem (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρv, hρv, Rb, hRb, Hcov⟩ := far_cover_56c hP S.isOpen hPP
  have hc2 : 0 < min c c₁ := lt_min hc hc₁
  have hC2 : 0 < max C C₁ := lt_max_of_lt_left hC
  obtain ⟨Ce, hCe, HN⟩ := grid_fr2 hd hc2 hC2 hβ hlh hχ hne hχD hLχ
  have hcA : 0 < cA := cA_pos
  obtain ⟨cs, hcsd⟩ : ∃ cs, cs = cA * cs0 * m₀ / (2 * Cn * C') := ⟨_, rfl⟩
  have hcs : 0 < cs := by rw [hcsd]; positivity
  refine ⟨cA * cs0 * m₀ / (2 * Cn), by positivity, (4 * Rb / cs + 2) ^ q, by positivity, ?_⟩
  intro L κ
  have hLt : Tendsto L (𝓝[>] 0) atTop := tendsto_logInv
  have hinj : ∀ h, 0 < h → IsGrid D h (t h) → Function.Injective (t h) := by
    rintro h hh ⟨m, hm, hte, -⟩ i j e
    rw [hte, hte] at e
    have e2 := smul_right_injective _ hh.ne' e
    refine hm (funext fun l => ?_)
    have := congrFun (congrArg WithLp.ofLp e2) l
    simpa [zE] using this
  have hbound : ∀ᶠ h in 𝓝[>] 0, ∀ u : ℝ, 0 ≤ u →
      lawG (SigP none f (t h) p₀) (supEv (SigP none f (t h)) p₀ (Pfar iβ P p₀ C₀ (L h)) u) ≤
        ENNReal.ofReal ((4 * Rb / cs + 2) ^ q * L h ^ ((2 * d + 3) * q) * exp (u / 2 - cA * cs0 * m₀ / (2 * Cn) * κ h)) := by
    filter_upwards [self_mem_nhdsWithin, ht, Hsep, HN, (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iic_mem_nhds one_pos),
      hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (cs / min (min ρa ρb) (min ρm ρv)),
      hLt.eventually_ge_atTop (8 * C' * cs / cs0), hLt.eventually_ge_atTop (8 * CA * Ce ^ 2 / (cA * cs0)),
      hLt.eventually_ge_atTop (20 * Ce)] with h hh hg hsep hN hh1 hL1 e0 e1 e2 e3 u _
    have hh0 : 0 < h := hh
    have hh1 : h ≤ 1 := hh1
    have hLd : Real.log (1 / h) = L h := rfl
    simp only [hLd] at hsep
    rw [hLd] at hN
    obtain ⟨hsep1, hsep2⟩ := hsep
    have hκh : κ h = n h / L h ^ (2 * d + 2) := rfl
    rw [hκh]
    have hn2 := Hn2 h hh0 hh1 (n h) (t h) hg
    have hti := hinj h hh0 hg
    have hlat : ∀ i, ∃ m : Fin d → ℤ, t h i = WithLp.toLp 2 (h • intVec m) := by
      obtain ⟨m, -, hte, -⟩ := hg
      exact fun i => ⟨m i, hte i⟩
    have hN := hN (n h) (t h) hg
    generalize L h = Λ at *
    have hΛ0 : 0 < Λ := by linarith
    obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = cs / Λ ^ (2 * d + 3) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρd]; positivity
    have hρle : ρ ≤ min (min ρa ρb) (min ρm ρv) := by
      have hmn : 0 < min (min ρa ρb) (min ρm ρv) := lt_min (lt_min hρa hρb) (lt_min hρm hρv)
      rw [div_le_iff₀ hmn] at e0
      rw [hρd, div_le_iff₀ (by positivity), mul_comm]
      refine e0.trans (mul_le_mul_of_nonneg_right ?_ hmn.le)
      exact le_self_pow₀ hL1 (by omega)
    have r1 := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have r2 := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have r3 := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have r4 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hAP : Pfar iβ P p₀ C₀ Λ ⊆ P := fun p hp => hp.1
    obtain ⟨s, hs1, hs2, hs3⟩ := Hcov _ hAP ρ hρ0 r4
    have hε : Ce / Λ ^ 2 ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hfcl : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c' C'', min c c₁ ≤ c' → C'' ≤ max C C₁ → ClassGh d βlo βhi c' C'' g →
        ClassGh d βlo βhi (min c c₁) (max C C₁) g := fun g c' C'' h1 h2 ⟨b, h3, h4, h5⟩ => ⟨b, h3, h4, h5.mono h1 h2⟩
    have hbrG : ∀ Q ∈ s, ClassGh d βlo βhi (min c c₁) (max C C₁) (br f Q (C4 q C * ρ)) := fun Q hQ =>
      hfcl _ _ _ (min_le_right _ _) (le_max_right _ _) ((Hm none P' f S).2 Q ρ hρ0 r3 (hs1 Q hQ).2)
    have hf0G : ClassGh d βlo βhi (min c c₁) (max C C₁) (f p₀) :=
      hfcl _ _ _ (min_le_left _ _) (le_max_left _ _) ((Hm none P' f S).1 p₀ (hPP hp₀))
    have hII := fun Q (hQ : Q ∈ s) => HII P' f S Q ρ hρ0 r2 (hs1 Q hQ).2 h hh0 (hLd ▸ hL1)
    rw [hLd] at hII
    have hmain := far_a_one S hc hC hPP hp₀ hti hAP s (fun Q hQ => (hs1 Q hQ).1) hs2 hh0
      (δ := C' * ρ * Λ) (ε := Ce / Λ ^ 2) (c₀ := cs0) (L := Λ) (by positivity)
      (fun Q hQ => (HI none P' f S Q ρ hρ0 r1 (hs1 Q hQ).2).2.1 (n h) (t h)) (fun Q hQ => (hII Q hQ).2.1)
      (fun Q hQ => by
        obtain ⟨g1, -, g3, g4⟩ := (hII Q hQ).2.2 (n h) (t h) hti hlat
        exact ⟨g1, g3, g4⟩) hκG (KG d 1 ⌈Λ ^ 2⌉₊ h) (statG χ h (KG d 1 ⌈Λ ^ 2⌉₊ h) (t h)) (by positivity) hε
      (fun Q hQ ω => by
        obtain ⟨b, h3, h4, h5⟩ := hbrG Q hQ
        exact h5.foldEu_pos hc2 hC2 (by linarith) hh0 ω)
      (hN _ hf0G) (fun Q hQ => hN _ (hbrG Q hQ)) (fun Q hQ => hsep2 Q (hs1 Q hQ).1.1 (hs1 Q hQ).1.2) u
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨b1, b2⟩ := grid_final hd (nn := (n h : ℝ)) (X := (1 / h) ^ d) (ε := Ce / Λ ^ 2) (Ce := Ce) hm₀ hcs0 hCn hC' hcsd hL1
      (by positivity) (Nat.cast_nonneg _) hn2 hsep1 hρd (by positivity) le_rfl e1 e2
    refine (exp_budget (Nat.cast_nonneg _) b1 b2).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [pow_mul, ← mul_pow]
    refine hs3.trans (pow_le_pow_left₀ (by positivity) ?_ q)
    have h1 : (1 : ℝ) ≤ Λ ^ (2 * d + 3) := one_le_pow₀ hL1
    have e : 4 * Rb / ρ = 4 * Rb / cs * Λ ^ (2 * d + 3) := by rw [hρd]; field_simp
    rw [e, add_mul]; linarith
  refine ⟨hbound, consequences_gen n (fun h => SigP none f (t h)) _ hp₀ ?_ hLt
    (N := fun h => (4 * Rb / cs + 2) ^ q * L h ^ ((2 * d + 3) * q)) (B := (4 * Rb / cs + 2) ^ q + ((2 * d + 3) * q : ℕ))
    (by positivity) ?_ ?_ ?_ hbound⟩
  · filter_upwards [self_mem_nhdsWithin, ht] with h hh hg
    have := specCov_posDef (hinj h hh hg) (S.integrable hc hC (hPP hp₀)) (S.pos hc (hPP hp₀))
    unfold SigP; simpa [nvar] using this
  · filter_upwards [self_mem_nhdsWithin, ht, hLt.eventually_ge_atTop 1,
      hLt.eventually (ev_rpow_exp ((2 * d + 4 : ℕ) : ℝ) hcn),
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iic_mem_nhds hhn1)] with h hh hg hL1 h2 hh1
    have hh0 : 0 < h := hh
    have hL0 : 0 < L h := by linarith
    have h3 := Hn1 h hh0 hh1 (n h) (t h) hg
    rw [Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h2
    have h4 : exp (L h) = 1 / h := exp_logInv hh0
    have h5 : 1 ≤ 1 / h := by rw [← h4]; exact Real.one_le_exp hL0.le
    have h6 : 1 / h ≤ (1 / h) ^ d := le_self_pow₀ h5 (by omega)
    show L h ^ 2 ≤ n h / L h ^ (2 * d + 2)
    rw [le_div_iff₀ (by positivity), ← pow_add, show 2 + (2 * d + 2) = 2 * d + 4 by ring]
    rw [h4] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left h6 hcn.le).trans h3)
  · filter_upwards [hLt.eventually_ge_atTop 1] with h hn
    have : 0 < L h := by linarith
    positivity
  · filter_upwards [hLt.eventually_ge_atTop 1] with h hn
    have hL0 : 0 < L h := by linarith
    have hCq : 0 < (4 * Rb / cs + 2) ^ q := by positivity
    generalize (2 * d + 3) * q = e
    rw [add_mul, Real.exp_add, Real.exp_natCast_mul]
    refine mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le
    · have := Real.add_one_le_exp ((4 * Rb / cs + 2) ^ q * L h); nlinarith
    · exact pow_le_pow_left₀ hL0.le (by have := Real.add_one_le_exp (L h); linarith) _

end MLEJets.Far56c
