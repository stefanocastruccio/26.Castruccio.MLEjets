import MLEJets.Bridge.ComposePart3Local
import GaussianLean.Elementary.SegmentBounds
import GaussianLean.Elementary.SetIntegralBounds

/-!
# Part 3 (grids, unknown smoothness): link for `lem:pc-near`; `P3HypPcNear` derived

The named hypothesis `P3HypPcNear` of `MLEJets.Skeleton.Part3` (`lem:pc-near`) says that, for every `C₀ ≥ 1` and closed
nonempty `H₁ ⊆ H`, all the hypotheses `AllHyp` hold on the near region
`Uₙ = {u ∈ U : |Δ_{ββ}u_β| < C₀/L}`, `𝒰ₙ = {u ∈ 𝒰 : |Δ_{ββ}u_β| < 2C₀/L}`. As in rounds 3a/12a/14a, a link
(`P3GridNearLink`) identifies the opaque atom `AssKiii` with Assumption K(iii) in centred coordinates
(`∫_{C_h}r_u² ≥ c|u|² - C₁` on `{|β-β₀| ≤ C₀/L}`, i.e. Assumption D there) and records the scales of
`sec:unknown` (`Δ ≥ 0`, `L > 0`, `Δ_{ββ}L → 0` since `Δ_{ββ} ≤ Ch^{d/2}`).

Proved (the proof of `lem:pc-near`):
* **(P)** `hypP_near`: the near sets are convex (strip in an affine coordinate), contain every ball for small `h`
  (`Δ_{ββ}L → 0`), and `Uₙ⁺ ⊂ 𝒰ₙ` (a unit cube moves `Δ_{ββ}u_β` by at most `Δ_{ββ} ≤ C₀/L`);
* **(K)** `hypK_near`: `|r_u| ≤ ∑_a|u_a|M_a = m̄_u` by integrating `lem:pc-symb`(b) from `0` to `u` in the convex `𝒰ₙ`
  (`GaussianLean.R1.mvt_jet`), `m̄_u ≤ C` on `C_h ∩ B(0,A)` from `|β-β₀| < C₀/L` and `M^h_β ≤ CL` there
  (`p3mbar_le_near`), hence `∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ 2C²(2A)^d` (`GaussianLean.setIntegral_sq_add_sq_le_ball`);
  then `lem:pc-K` (`hypPcK_of_link`) with Assumption K(iii);
* **(F1)–(F5), (E), (N), (B)**: from the local hypotheses and (F5) (`thm:lanS`, i.e. `P3_thm_lan`) and the global
  verification on `𝒰ₙ` (`HypGlobalVerif`, `lem:pc-symb`(b) and `lem:pc-nuis` on `𝒰ₙ`);
* `p3HypPcNear_of_link`: `P3HypPcNear` from the above.

Named inputs (class 2), each the exact statement of an unformalized step of `supp/part3.tex`:
* `HypGlobalVerif` on `𝒰ₙ` (already a named hypothesis: `thm:lk-verify` with `lem:pc-symb`(b), `lem:pc-nuis`);
* `P3PcSymbNear` (`lem:pc-symb`(b) on `𝒰ₙ`, read as the gradient of `u ↦ r_u(ω)`, `ω ∈ C_h`:
  `|∂_{u_a}r_u| ≤ C_sΔ_{aa}M^h_a`, with `F_{0,h} ≠ 0`);
* `P3EnvNear` (the envelopes of `app:unknown` on `C_h ∩ B(0,A)`: `M^h_a ≤ C_A` for `a ≠ β`, `M^h_β ≤ C_AL`);
* `P3RawNear` (`Θ` bounded in centred coordinates on the near region: `|ϑᶜ_a - ϑᶜ_{0a}| ≤ C + 4C₀` for `a ≠ β`);
* `P3PcKLowerFrom` (`lem:pc-lower` for `s = r_u` as used in `lem:pc-K`, under its hypothesis
  `∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ C_A`), and `P3PcKSpec` (`1 + r_u ∈ [c,C]`) on `Uₙ`.

Restated without `P3HypPcNear`: `P3_thm_jointbeta_near`, `P3_thm_globalmle_near`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

set_option linter.unusedSectionVars false

variable {d q r : ℕ} {M : P3Model q r}

/-! ### Definitions and named inputs -/

/-- The symbol `r_u = f_{u,h}/f_{0,h} - 1` on `C_h` (`fu n u` the density at the local coordinate `u`). -/
noncomputable def p3r (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ) (n : ℕ) (u : P3Vec q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (h n) (fu n u) ω / foldSum (h n) (fu n 0) ω - 1

/-- `m̄_u = ∑_a |u_a|M_a` with `M_a = C_sΔ_{aa}M^h_a`. -/
noncomputable def p3mbar (Δ : ℕ → Fin q → ℝ) (Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ) (Cs : ℝ) (n : ℕ) (u : P3Vec q)
    (ω : Fin d → ℝ) : ℝ :=
  ∑ a, |u a| * (Cs * (Δ n a * Mh n a ω))

/-- **Structural link for `lem:pc-near`**: the scales of `sec:unknown` and Assumption K(iii) (the atom `AssKiii`):
for every `C₀ ≥ 1`, Assumption D holds on `{u ∈ U : |Δ_{ββ}u_β| ≤ C₀/L}`. -/
structure P3GridNearLink (G : P3Grid M) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P3Vec q)) : Prop where
  Δ_nonneg : ∀ n a, 0 ≤ M.Δ n a
  Lh_pos : ∀ᶠ n in atTop, 0 < Lh n
  /-- `Δ_{ββ} ≤ Ch^{d/2} = o(1/L)` -/
  scale : Tendsto (fun n => |M.Δ n iβ| * Lh n) atTop (𝓝 0)
  Kiii : G.AssKiii → ∀ C0 : ℝ, 1 ≤ C0 → G.AssD (fun n => {u | u ∈ U n ∧ |M.Δ n iβ * u iβ| ≤ C0 / Lh n})

/-- **Named input: `lem:pc-symb`(b) on `𝒰ₙ`** (under Assumption K(i)), read as the gradient of `u ↦ r_u(ω)` for
`ω ∈ C_h`: `F_{0,h}(ω) ≠ 0`, `Dr n v ω` is the derivative at `v ∈ 𝒰ₙ` and `|∂_{u_a}r| ≤ C_sΔ_{aa}M^h_a`. -/
def P3PcSymbNear (G : P3Grid M) (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ)
    (Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)) (Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ) (Cs : ℝ)
    (S : ℕ → Set (P3Vec q)) : Prop :=
  G.AssABunif → ∀ᶠ n in atTop, ∀ ω ∈ gridCube (d := d) (h n) 0, foldSum (h n) (fu n 0) ω ≠ 0 ∧
    ∀ v : Fin q → ℝ, WithLp.toLp 2 v ∈ S n →
      HasFDerivAt (fun w : Fin q → ℝ => p3r h fu n (WithLp.toLp 2 w) ω) (Dr n v ω) v ∧
      ∀ a, |Dr n v ω (Pi.single a 1)| ≤ Cs * (M.Δ n a * Mh n a ω)

/-- **Named input: envelopes of `app:unknown` on bounded frequencies**: on `C_h ∩ B(0,A)`, `M^h_a ≥ 0`,
`M^h_a ≤ C_A` (`a ≠ β`) and `M^h_β ≤ C_AL` (`M^h_β ≍ Λ_h ≤ CL`). -/
def P3EnvNear (h : ℕ → ℝ) (Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ) (iβ : Fin q) (Lh : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ CM : ℝ, ∀ᶠ n in atTop, ∀ ω ∈ gridCube (d := d) (h n) 0 ∩ Metric.closedBall 0 A,
    (∀ a, 0 ≤ Mh n a ω) ∧ (∀ a, a ≠ iβ → Mh n a ω ≤ CM) ∧ Mh n iβ ω ≤ CM * Lh n

/-- **Named input: `Θ` bounded in centred coordinates on the near region** (`|τᶜ-τᶜ₀| ≤ |τ-τ₀| + 2|β-β₀|L`):
`|Δ_{aa}u_a| ≤ B` for `a ≠ β`, `u ∈ Uₙ`. -/
def P3RawNear (M : P3Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P3Vec q)) : Prop :=
  ∀ C0 : ℝ, 1 ≤ C0 → ∃ B : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P3near M iβ Lh C0 U n, ∀ a, a ≠ iβ → |M.Δ n a * u a| ≤ B

/-- **Named input: `lem:pc-lower` for `s = r_u` as applied in `lem:pc-K`**, under the integral hypothesis of
`lem:pc-K` (`∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ C_A` for every `A`): the conclusion `P3PcKLower`. -/
def P3PcKLowerFrom (G : P3Grid M) (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ)
    (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (mbar : ℕ → P3Vec q → (Fin d → ℝ) → ℝ)
    (U : ℕ → Set (P3Vec q)) : Prop :=
  G.AssABunif → (∀ A : ℝ, 0 ≤ A → ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      ∫ ω in gridCube (d := d) (h n) 0 ∩ Metric.closedBall 0 A, (p3r h fu n u ω ^ 2 + mbar n u ω ^ 2) ≤ CA) →
    P3PcKLower G h fu Sig U

/-! ### (P) on the near region -/

variable {iβ : Fin q} {Lh : ℕ → ℝ}

lemma near_ball_eventually (hscale : Tendsto (fun n => |M.Δ n iβ| * Lh n) atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop, 0 < Lh n) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → |M.Δ n iβ * u iβ| < c / Lh n := by
  set T' := max T 0 + 1 with hT'
  have hT'0 : 0 < T' := by positivity
  have hev := hscale.eventually (gt_mem_nhds (show (0:ℝ) < c / T' by positivity))
  filter_upwards [hev, hL] with n h1 h2 u hu
  have hu' : |u iβ| ≤ T' := by
    have := PiLp.norm_apply_le u iβ
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left T 0]
  rw [abs_mul, lt_div_iff₀ h2]
  calc |M.Δ n iβ| * |u iβ| * Lh n ≤ |M.Δ n iβ| * T' * Lh n := by gcongr
    _ = (|M.Δ n iβ| * Lh n) * T' := by ring
    _ < c / T' * T' := mul_lt_mul_of_pos_right h1 hT'0
    _ = c := by field_simp

lemma delta_lt_eventually (hscale : Tendsto (fun n => |M.Δ n iβ| * Lh n) atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop, 0 < Lh n) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, |M.Δ n iβ| < c / Lh n := by
  filter_upwards [hscale.eventually (gt_mem_nhds hc), hL] with n h1 h2
  rwa [lt_div_iff₀ h2]

lemma subset_p3cubeHull (S : Set (P3Vec q)) : S ⊆ P3cubeHull S := by
  intro y hy
  refine ⟨fun i => ⌊y i⌋, ⟨y, hy, fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩,
    fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

lemma convex_near {S : Set (P3Vec q)} (hS : Convex ℝ S) (δ c : ℝ) :
    Convex ℝ {u | u ∈ S ∧ |δ * u iβ| < c} := by
  have h : {u : P3Vec q | |δ * u iβ| < c} = (fun u : P3Vec q => δ * u iβ) ⁻¹' Metric.ball 0 c := by
    ext u; simp
  have hl : IsLinearMap ℝ (fun u : P3Vec q => δ * u iβ) :=
    ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩
  have := hS.inter ((convex_ball (0 : ℝ) c).is_linear_preimage hl)
  rw [← h] at this
  exact this

/-- **(P) of `lem:pc-near`**: from (P) for `(𝒰, U)` (images of `Θ'`, `Θ`) and `Δ_{ββ}L → 0`, (P) holds for the near
sets `𝒰ₙ = {u ∈ 𝒰 : |Δ_{ββ}u_β| < 2C₀/L}`, `Uₙ = {u ∈ U : |Δ_{ββ}u_β| < C₀/L}`. -/
theorem hypP_near {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hP : M.HypP calU U H H1)
    (hscale : Tendsto (fun n => |M.Δ n iβ| * Lh n) atTop (𝓝 0)) (hL : ∀ᶠ n in atTop, 0 < Lh n)
    {C0 : ℝ} (hC0 : 0 < C0) :
    M.HypP (P3near M iβ Lh (2 * C0) calU) (P3near M iβ Lh C0 U) H H1 where
  calU_convex n := convex_near (hP.calU_convex n) _ _
  calU_ball T := by
    filter_upwards [hP.calU_ball T, near_ball_eventually hscale hL (by positivity : (0:ℝ) < 2 * C0) T]
      with n h1 h2 u hu
    exact ⟨h1 hu, h2 u (mem_closedBall_zero_iff.1 hu)⟩
  U_ball T := by
    filter_upwards [hP.U_ball T, near_ball_eventually hscale hL hC0 T] with n h1 h2 u hu
    exact ⟨h1 hu, h2 u (mem_closedBall_zero_iff.1 hu)⟩
  U_cubes := by
    filter_upwards [hP.U_cubes, delta_lt_eventually hscale hL hC0] with n h1 h2 x hx
    obtain ⟨k, ⟨y, hy, hyk⟩, hxk⟩ := hx
    refine ⟨h1 ⟨k, ⟨y, hy.1, hyk⟩, hxk⟩, ?_⟩
    have hxy : |x iβ - y iβ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hyk iβ).1, (hyk iβ).2, (hxk iβ).1, (hxk iβ).2]
    have e : M.Δ n iβ * x iβ = M.Δ n iβ * y iβ + M.Δ n iβ * (x iβ - y iβ) := by ring
    calc |M.Δ n iβ * x iβ| ≤ |M.Δ n iβ * y iβ| + |M.Δ n iβ| * |x iβ - y iβ| := by
          rw [e, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |M.Δ n iβ * y iβ| + |M.Δ n iβ| := by
          have := abs_nonneg (M.Δ n iβ); nlinarith
      _ < C0 / Lh n + C0 / Lh n := add_lt_add hy.2 h2
      _ = 2 * C0 / Lh n := by ring
  H_compact := hP.H_compact
  H_convex := hP.H_convex
  η0_mem := hP.η0_mem
  H1_sub := hP.H1_sub
  H1_closed := hP.H1_closed
  H1_ne := hP.H1_ne

/-! ### (K) on the near region -/

variable {h : ℕ → ℝ} {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}

/-- **Integrating `lem:pc-symb`(b) from `0` to `u`**: if `S` is convex, contains `0` and `u`, and `r` has the
partial-derivative bounds of `P3PcSymbNear` on `S` at `ω`, then `|r_u(ω)| ≤ m̄_u(ω)`. -/
lemma abs_p3r_le_mbar {S : Set (P3Vec q)} (hS : Convex ℝ S) (h0 : (0 : P3Vec q) ∈ S) {u : P3Vec q} (hu : u ∈ S)
    {n : ℕ} {ω : Fin d → ℝ} (hF0 : foldSum (h n) (fu n 0) ω ≠ 0)
    (hD : ∀ v : Fin q → ℝ, WithLp.toLp 2 v ∈ S →
      HasFDerivAt (fun w : Fin q → ℝ => p3r h fu n (WithLp.toLp 2 w) ω) (Dr n v ω) v ∧
      ∀ a, |Dr n v ω (Pi.single a 1)| ≤ Cs * (M.Δ n a * Mh n a ω)) :
    |p3r h fu n u ω| ≤ p3mbar M.Δ Mh Cs n u ω := by
  have := GaussianLean.R1.mvt_jet (fun w : Fin q → ℝ => p3r h fu n (WithLp.toLp 2 w) ω) (fun v => Dr n v ω)
    {w | WithLp.toLp 2 w ∈ S} (WithLp.ofLp u)
    (fun t ht => by
      show WithLp.toLp 2 (t • WithLp.ofLp u) ∈ S
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact hS.smul_mem_of_zero_mem h0 hu ht)
    (fun v hv => (hD v hv).1) (fun a => Cs * (M.Δ n a * Mh n a ω)) (fun v hv a => (hD v hv).2 a)
  have hz : p3r h fu n 0 ω = 0 := by
    simp only [p3r]; rw [div_self hF0]; ring
  simpa [hz, p3mbar] using this

/-- **`m̄_u ≤ C` on `C_h ∩ B(0,A)` for `u` in the near region**: `|β-β₀|M^h_β ≤ (C₀/L)C_AL = C₀C_A`, the other
coordinates bounded. -/
lemma p3mbar_le_near {n : ℕ} {u : P3Vec q} {ω : Fin d → ℝ} {C0 B CM : ℝ} (hC0 : 0 ≤ C0) (hCs : 0 ≤ Cs)
    (hΔ : ∀ a, 0 ≤ M.Δ n a) (hL : 0 < Lh n) (hu : |M.Δ n iβ * u iβ| < C0 / Lh n)
    (hraw : ∀ a, a ≠ iβ → |M.Δ n a * u a| ≤ B)
    (hM0 : ∀ a, 0 ≤ Mh n a ω) (hMa : ∀ a, a ≠ iβ → Mh n a ω ≤ CM) (hMβ : Mh n iβ ω ≤ CM * Lh n) :
    p3mbar M.Δ Mh Cs n u ω ≤ q * (Cs * (max B 0 * max CM 0 + C0 * max CM 0)) := by
  have hterm : ∀ a, |u a| * (Cs * (M.Δ n a * Mh n a ω)) ≤ Cs * (max B 0 * max CM 0 + C0 * max CM 0) := by
    intro a
    have e : |u a| * (Cs * (M.Δ n a * Mh n a ω)) = Cs * (|M.Δ n a * u a| * Mh n a ω) := by
      rw [abs_mul, abs_of_nonneg (hΔ a)]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hCs
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    have hC0' : 0 ≤ max CM 0 := le_max_right _ _
    by_cases ha : a = iβ
    · subst ha
      have h1 : |M.Δ n a * u a| * Mh n a ω ≤ C0 / Lh n * (max CM 0 * Lh n) :=
        mul_le_mul hu.le (hMβ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)) (hM0 a)
          (div_nonneg hC0 hL.le)
      have h2 : C0 / Lh n * (max CM 0 * Lh n) = C0 * max CM 0 := by field_simp
      nlinarith
    · have h1 : |M.Δ n a * u a| * Mh n a ω ≤ max B 0 * max CM 0 :=
        mul_le_mul ((hraw a ha).trans (le_max_left _ _)) ((hMa a ha).trans (le_max_left _ _)) (hM0 a) hB0
      nlinarith [mul_nonneg hC0 hC0']
  calc p3mbar M.Δ Mh Cs n u ω ≤ ∑ _a : Fin q, Cs * (max B 0 * max CM 0 + C0 * max CM 0) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = q * (Cs * (max B 0 * max CM 0 + C0 * max CM 0)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {G : P3Grid M} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **(K) of `lem:pc-near`**: on `Uₙ = {u ∈ U : |Δ_{ββ}u_β| < C₀/L}`, both divergences are `≥ c|u|² - C`.
Proof: `|r_u| ≤ m̄_u` (`abs_p3r_le_mbar`, on the convex `𝒰ₙ ∋ 0, u`), `m̄_u ≤ C` on `C_h ∩ B(0,A)`
(`p3mbar_le_near`), so `∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ 2C²(2A)^d`; Assumption K(iii) (link) is Assumption D on `Uₙ`;
then `lem:pc-K` (`hypPcK_of_link`). -/
theorem hypK_near {calU U : ℕ → Set (P3Vec q)} (hc : P3IsCovAt M Sig dSig) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {H : Set (P3Vec r)} (hP : M.HypP calU U H H) {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh C0 U)) (hAu : G.AssABunif) (hKiii : G.AssKiii) :
    M.HypK (P3near M iβ Lh C0 U) := by
  have hD : G.AssD (P3near M iβ Lh C0 U) := by
    obtain ⟨c, C, hc', hev⟩ := LN.Kiii hKiii C0 hC0
    exact ⟨c, C, hc', hev.mono fun n hn u hu => hn u ⟨hu.1, hu.2.le⟩⟩
  have hPn := hypP_near hP LN.scale LN.Lh_pos (C0 := C0) (by linarith)
  refine hypPcK_of_link hc LK _ (hlow hAu ?_) hspec hAu hD
  intro A hA
  obtain ⟨CM, hCM⟩ := henv A hA
  obtain ⟨B, hB⟩ := hraw C0 hC0
  refine ⟨2 * (q * (Cs * (max B 0 * max CM 0 + C0 * max CM 0))) ^ 2 * (2 * A) ^ d, ?_⟩
  filter_upwards [hsymb hAu, hCM, hB, LN.Lh_pos, hPn.calU_ball 0, hPn.U_cubes] with n hs hm hb hL h0 hcube u hu
  have h0' : (0 : P3Vec q) ∈ P3near M iβ Lh (2 * C0) calU n := h0 (Metric.mem_closedBall_self le_rfl)
  have hu' : u ∈ P3near M iβ Lh (2 * C0) calU n := hcube (subset_p3cubeHull _ hu)
  refine setIntegral_sq_add_sq_le_ball hA (fun ω hω => ?_) (fun ω hω => ?_)
  · exact abs_p3r_le_mbar (hPn.calU_convex n) h0' hu' (hs ω hω.1).1 (hs ω hω.1).2
  · obtain ⟨hM0, hMa, hMβ⟩ := hm ω hω
    exact p3mbar_le_near (by linarith) hCs (LN.Δ_nonneg n) hL hu.2 (hb u hu) hM0 hMa hMβ

/-! ### `P3HypPcNear` derived -/

/-- **`lem:pc-near`** under the links: `P3HypPcNear` is derived from (P) for `(𝒰, U, H)`, the local hypotheses and
(F5) at the truth (`thm:lanS`), the global verification on the near sets `𝒰ₙ` (`HypGlobalVerif`) and the named inputs
of (K) (`P3PcSymbNear`, `P3EnvNear`, `P3RawNear`, `P3PcKLowerFrom`, `P3PcKSpec`). -/
theorem p3HypPcNear_of_link {calU U : ℕ → Set (P3Vec q)} (hc : P3IsCovAt M Sig dSig)
    (LN : P3GridNearLink G iβ Lh U) (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) {H : Set (P3Vec r)} (hP : M.HypP calU U H H)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) H)
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U)) :
    P3HypPcNear G nobs iβ Lh U calU H := by
  intro _ _ hAu hKiii hH C0 hC0 H1 hH1 hcl hne
  have hPn := hypP_near (hP.with_H1 hH1 hcl hne) LN.scale LN.Lh_pos (C0 := C0) (by linarith)
  obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob C0 hC0 hAu hH
  exact ⟨hPn, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN,
    hypK_near hc LN LK hP hC0 (hsymb C0 hC0) hCs henv hraw (hlow C0 hC0) (hspec C0 hC0) hAu hKiii, hB⟩

/-! ### Restated Part 3 theorems without `P3HypPcNear` -/

open P3Model P3Grid

/-- **`thm:jointbeta` / `thm:globalmle` (and `thm:grid`(c))** without `P3HypPcNear`: every maximizer over `Θ × H₁`
has `Δ⁻¹(ϑ̂ᶜ-ϑᶜ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. The local hypotheses and (F5) come from `thm:lanS` (`P3_thm_lan`; its
`HypPcLocal` is derived by `hypPcLocal_of_link`), the rest of `lem:pc-near` from `p3HypPcNear_of_link`.
Named hypotheses: those of `P3_thm_lan`, `P3HypCorFarGrid`, `P3HypLeCam1`, `P3LkMain`(c),(d1), `HypGlobalVerif` on
`𝒰ₙ`, and the named inputs of `hypK_near`. -/
theorem P3_thm_jointbeta_near (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (hc : P3IsCovAt M Sig dSig) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfold : G.HypFold) (henvP : G.HypPcEnv) (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ)
    (hnorm : G.normJ) (hC2 : G.AssC2 Γ)
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r) (hP : M.HypP calU U H H)
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) H)
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U))
    (hfar : P3HypCorFarGrid G iβ Lh U H) (hlecam : P3HypLeCam1 M ηc)
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  obtain ⟨_, hL, hF5, -⟩ := P3_thm_lan G nobs Γ tool hfold henvP hinfo hloc hnorm hA hC1 hC2
  exact P3_thm_jointbeta G nobs tool iβ Lh U calU H H1 ηc hfar
    (p3HypPcNear_of_link hc LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec) hlecam
    hA hC1 hAu hband hKiii hH hH1 hcl hηc

/-- **`thm:globalmle`** (no nuisance) without `P3HypPcNear`: every maximizer over `Θ` has
`Δ⁻¹(ϑ̂ᶜ-ϑᶜ₀) = Γₙ⁻¹Zₙ + o_P(1)` and (if measurable) `⇒ N(0,Γ⁻¹)`. Named hypotheses as in
`P3_thm_jointbeta_near`, without `P3HypLeCam1`. -/
theorem P3_thm_globalmle_near (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (hc : P3IsCovAt M Sig dSig) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfold : G.HypFold) (henvP : G.HypPcEnv) (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ)
    (hnorm : G.normJ) (hC2 : G.AssC2 Γ)
    (hP : M.HypP calU U {M.η0} {M.η0})
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) {M.η0})
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U))
    (hfar : P3HypCorFarGrid G iβ Lh U {M.η0})
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ := P3_thm_lan G nobs Γ tool hfold henvP hinfo hloc hnorm hA hC1 hC2
  exact P3_thm_globalmle G nobs tool iβ Lh U calU Γ hfar
    (p3HypPcNear_of_link hc LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec)
    hA hC1 hAu hband hKiii hΓn hC2.2 hclt

end MLEJets.Bridge
