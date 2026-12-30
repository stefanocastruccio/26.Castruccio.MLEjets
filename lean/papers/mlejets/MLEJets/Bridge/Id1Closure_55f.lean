import MLEJets.Bridge.Id1W_55f
import GaussianLean.Traces.DesignInfoMeasurable

/-!
# the abstract design predicate, and (ID1) on it (repeated locations allowed)

The lower bounds of `prop:nlbeta` use the design only through local-polynomial weights (W1)-(W4). The whitening of the
noiseless covariance needs distinct locations; every noisy quantity is continuous in the locations, so it is enough that
the design is a LIMIT of designs carrying weights with the same constants:

* `splice_55f`: a statement "for some `J`, eventually in `n`" that fails on open sets passes from sequences in `G n` to
  sequences in `closure (G n)`;
* `continuous_trInv_55f`: `y ↦ tr(S(y)⁻¹A(y)S(y)⁻¹A(y))` is continuous;
* `Id1At_55f P L K xd σ₀² K'`: the statement of (ID1) (`id1_noisy_of_quSymEnv_53c`) at the frequency `K'`, for all data;
* `id1At_of_quasiUnif_55f` (Construction 2), **`id1At_of_closure_55f`** (`xd n ∈ closure {x' | LprAt_55f …}`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open GaussianLean.Taper (closeExp SlowVar)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Splicing**: if every sequence in `G n` avoids `Fail J n` eventually for some `J`, and `Fail J n` is open and
decreasing in `J`, the same holds for sequences in `closure (G n)`. -/
theorem splice_55f {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] (G : ∀ n, Set (X n)) (Fail : ℕ → ∀ n, Set (X n))
    (hanti : ∀ i j, i ≤ j → ∀ n, Fail j n ⊆ Fail i n) (hop : ∀ j n, IsOpen (Fail j n)) (x : ∀ n, X n)
    (hcl : ∀ᶠ n in atTop, x n ∈ closure (G n))
    (H : ∀ y : ∀ n, X n, (∀ᶠ n in atTop, y n ∈ G n) → ∃ J, ∀ᶠ n in atTop, y n ∉ Fail J n) :
    ∃ J, ∀ᶠ n in atTop, x n ∉ Fail J n := by
  classical
  let A : ℕ → ℕ → Prop := fun n j => (G n ∩ Fail j n).Nonempty
  have hy : ∀ n, ∃ y : X n, ((G n).Nonempty → y ∈ G n) ∧
      ∀ j ≤ n, A n j → y ∈ Fail j n := by
    intro n
    by_cases h : ∃ j ≤ n, A n j
    · obtain ⟨j, hj, hA⟩ := h
      have hg : A n (Nat.findGreatest (A n) n) := Nat.findGreatest_spec hj hA
      obtain ⟨y, hyG, hyF⟩ := hg
      exact ⟨y, fun _ => hyG, fun i hi hAi => hanti _ _ (Nat.le_findGreatest hi hAi) n hyF⟩
    · by_cases hG : (G n).Nonempty
      · obtain ⟨y, hy⟩ := hG
        exact ⟨y, fun _ => hy, fun j hj hA => absurd ⟨j, hj, hA⟩ h⟩
      · exact ⟨x n, fun h' => absurd h' hG, fun j hj hA => absurd ⟨j, hj, hA⟩ h⟩
  choose y hy1 hy2 using hy
  obtain ⟨J, hJ⟩ := H y (by
    filter_upwards [hcl] with n hn
    exact hy1 n (closure_nonempty_iff.1 ⟨_, hn⟩))
  refine ⟨J, ?_⟩
  filter_upwards [hJ, hcl, eventually_ge_atTop J] with n h1 h2 h3 h4
  obtain ⟨z, hzF, hzG⟩ := mem_closure_iff.1 h2 _ (hop J n) h4
  exact h1 (hy2 n J h3 ⟨z, hzG, hzF⟩)

/-- Continuity of `S⁻¹` in the parameter, `S` invertible. -/
theorem continuous_inv_55f {X : Type*} [TopologicalSpace X] {k : ℕ} {S : X → Matrix (Fin k) (Fin k) ℝ}
    (hS : Continuous S) (hu : ∀ x, IsUnit (S x).det) : Continuous fun x => (S x)⁻¹ := by
  have e : (fun x => (S x)⁻¹) = fun x => ((S x).det)⁻¹ • (S x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hS.matrix_det.inv₀ fun x => (hu x).ne_zero).smul hS.matrix_adjugate

/-- `y ↦ tr(S(y)⁻¹A(y)S(y)⁻¹B(y))` is continuous. -/
theorem continuous_trInv_55f {X : Type*} [TopologicalSpace X] {k : ℕ} {S A B : X → Matrix (Fin k) (Fin k) ℝ}
    (hS : Continuous S) (hu : ∀ x, IsUnit (S x).det) (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => ((S x)⁻¹ * A x * (S x)⁻¹ * B x).trace := by
  have hi := continuous_inv_55f hS hu
  exact (((hi.matrix_mul hA).matrix_mul hi).matrix_mul hB).matrix_trace

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **(ID1) at the frequency `K'`** for the noisy general family: the statement of `id1_noisy_of_quSymEnv_53c`, for every
norming, excision radius and truncated-symbol data. The only way the design enters the (ID1) field bound. -/
def Id1At_55f (Kp : ℕ → ℝ) : Prop :=
  ∀ (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {p : ℕ} (γ : Fin p → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {C₀ A C0' Cs' cB CB : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hC0' : 0 < C0') (hCs' : 1 ≤ Cs') (hcB : 0 < cB)
    (U : ℕ → Set (P2Vec (q + 1))) (S : ℕ → P2Vec (q + 1) → E → ℝ) (I : ℕ → P2Vec (q + 1) → ℝ)
    (hS : ∀ᶠ n in atTop, ∀ u ∈ U n, QuSymEnv P.f0 γ C₀ A C0' Cs' cB CB (ρ n) (Kp n) (S n u) (I n u)),
    ∃ c₁ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c₁ * I n u - C₁ -
        C₂ * ((|(P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq| / θ n) ^ 2 * bSqP d 0 (Kp n)) -
        (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
            (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S n u ω * P.f0 ω) +
              ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1)) *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
            (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S n u ω * P.f0 ω) +
              ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1))).trace ≤
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace

/-- (ID1) on a design filling `D₂` at rate `h_n` (Construction 2; `id1_noisy_of_quSymEnv_53c`). -/
theorem id1At_of_quasiUnif_55f (hd : 1 ≤ d) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) :
    P.Id1At_55f L K xd σ0sq hσ Kp := by
  intro Δ hΔ ρ hρT hρK θ hθ hθ0 p γ hγ C₀ A C0' Cs' cB CB hC₀ hA hC0' hCs' hcB U S I hS
  exact P.id1_noisy_of_quSymEnv_53c L K xd Δ hΔ σ0sq hσ hd hii hDi m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN ρ hρT
    hρK θ hθ hθ0 γ hγ hC₀ hA hC0' hCs' hcB U S I hS

/-- `QuSymEnv` at `I` gives `QuSymEnv` at `max(I, 0)`. -/
theorem quSymEnv_max_55f {p : ℕ} {f0 : E → ℝ} {γ : Fin p → ℝ} {C₀ A C0' Cs cB CB ρ K : ℝ} {G : E → ℝ} {I : ℝ}
    (h : QuSymEnv f0 γ C₀ A C0' Cs cB CB ρ K G I) : QuSymEnv f0 γ C₀ A C0' Cs cB CB ρ K G (max I 0) := by
  obtain ⟨g₁, g₂, Bw, B, c, vβ, v, m, o, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18⟩ := h
  exact ⟨g₁, g₂, Bw, B, c, vβ, v, m, o, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    max_le h18 (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)⟩

set_option maxHeartbeats 4000000 in
/-- **(ID1) on limits of designs carrying local-polynomial weights** (repeated locations allowed). -/
theorem id1At_of_closure_55f (hd : 1 ≤ d) (hii : SlowVar P.f0)
    {K₁ : Set E} (hDi : (interior K₁).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 + d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κd : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κd n)
    (hreg : ∀ᶠ n in atTop, xd n ∈ closure {x' | LprAt_55f m K₁ (h n) CW (κd n) x'})
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, κd n * (1 + Kp n) ^ (2 * P.β0) ≤ CK) :
    P.Id1At_55f L K xd σ0sq hσ Kp := by
  intro Δ hΔ ρ hρT hρK θ hθ hθ0 p γ hγ C₀ A C0' Cs' cB CB hC₀ hA hC0' hCs' hcB U S I hS
  -- the two traces as functions of the locations
  let G : ∀ n, (Fin (K n) → E) → P2Vec (q + 1) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun n y u =>
    specCov volume y ((P.noisyCov L K xd Δ hΔ σ0sq hσ).F n u P.η0) + (P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u • 1
  let Y : ∀ n, (Fin (K n) → E) → P2Vec (q + 1) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun n y u =>
    G n y u - G n y 0 - (specCov volume y (fun ω => S n u ω * P.f0 ω) +
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1)
  let T1 : ∀ n, (Fin (K n) → E) → P2Vec (q + 1) → ℝ := fun n y u =>
    ((G n y 0)⁻¹ * Y n y u * (G n y 0)⁻¹ * Y n y u).trace
  let T2 : ∀ n, (Fin (K n) → E) → P2Vec (q + 1) → ℝ := fun n y u =>
    ((G n y 0)⁻¹ * (G n y u - G n y 0) * (G n y 0)⁻¹ * (G n y u - G n y 0)).trace
  let R : ∀ n, P2Vec (q + 1) → ℝ := fun n u =>
    (|(P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq| / θ n) ^ 2 * bSqP d 0 (Kp n)
  have hR0 : ∀ n u, 0 ≤ R n u := fun n u => mul_nonneg (sq_nonneg _) (bSqP_nonneg_53c _ _)
  have hGc : ∀ n u, Continuous fun y => G n y u := fun n u =>
    (continuous_specCov ((P.noisyCov L K xd Δ hΔ σ0sq hσ).F_int n u P.η0)).add continuous_const
  have hGu : ∀ n u y, IsUnit (G n y u).det := fun n u y =>
    ((P.noisyCov L K (fun m => if hm : m = n then hm ▸ y else xd m) Δ hΔ σ0sq hσ).Sig_pd n u P.η0 |> fun hp => by
      have e : G n y u = (P.noisyCov L K (fun m => if hm : m = n then hm ▸ y else xd m) Δ hΔ σ0sq hσ).Sig n u
          P.η0 := by
        show _ = specCov volume ((fun m => if hm : m = n then hm ▸ y else xd m) n) _ + _
        simp only [dite_true]
        rfl
      rw [e]; exact (Matrix.isUnit_iff_isUnit_det _).1 hp.isUnit)
  let V : ∀ n, Set (P2Vec (q + 1)) := fun n => {u | u ∈ U n ∧ Integrable (fun ω => S n u ω * P.f0 ω)}
  let Fail : ℕ → ∀ n, Set (Fin (K n) → E) := fun J n => {y | ∃ u ∈ V n,
    T2 n y u < 1 / ((J : ℝ) + 1) * max (I n u) 0 - J - J * R n u - T1 n y u}
  have hT1c : ∀ n, ∀ u ∈ V n, Continuous fun y => T1 n y u := fun n u hu => by
    have hY : Continuous fun y => Y n y u :=
      ((hGc n u).sub (hGc n 0)).sub ((continuous_specCov hu.2).add continuous_const)
    exact continuous_trInv_55f (hGc n 0) (hGu n 0) hY hY
  have hT2c : ∀ n u, Continuous fun y => T2 n y u := fun n u =>
    continuous_trInv_55f (hGc n 0) (hGu n 0) ((hGc n u).sub (hGc n 0)) ((hGc n u).sub (hGc n 0))
  have hop : ∀ J n, IsOpen (Fail J n) := fun J n => by
    have e : Fail J n = ⋃ u ∈ V n, {y | T2 n y u < 1 / ((J : ℝ) + 1) * max (I n u) 0 - J - J * R n u - T1 n y u} := by
      ext y; simp only [Fail, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [e]
    exact isOpen_biUnion fun u hu => isOpen_lt (hT2c n u) (continuous_const.sub (hT1c n u hu))
  have hanti : ∀ i j, i ≤ j → ∀ n, Fail j n ⊆ Fail i n := by
    rintro i j hij n y ⟨u, hu, hy⟩
    refine ⟨u, hu, hy.trans_le ?_⟩
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_max_right (I n u) 0)
    have h3 := mul_le_mul_of_nonneg_right hij' (hR0 n u)
    linarith
  obtain ⟨J, hJ⟩ := splice_55f (fun n => {x' | LprAt_55f m K₁ (h n) CW (κd n) x'}) Fail hanti hop xd hreg (by
    intro y hy
    obtain ⟨c₁, C₁, C₂, hc₁, hC₂, Hy⟩ := P.id1_noisy_of_lprAt_55f L K y Δ hΔ σ0sq hσ hd hii hDi m hmd hβm h hh hh0
      κd hκ0 hy Kp hKp hKpT hKpN ρ hρT hρK θ hθ hθ0 γ hγ hC₀ hA hC0' hCs' hcB U S (fun n u => max (I n u) 0)
      (hS.mono fun n hn u hu => quSymEnv_max_55f (hn u hu))
    obtain ⟨J, hJ⟩ := exists_nat_ge (max (1 / c₁) (max C₁ C₂))
    have hJ1 : 1 / c₁ ≤ J := (le_max_left _ _).trans hJ
    have hJ2 : C₁ ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
    have hJ3 : C₂ ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
    refine ⟨J, ?_⟩
    filter_upwards [Hy] with n hn
    rintro ⟨u, hu, hlt⟩
    have h1 : c₁ * max (I n u) 0 - C₁ - C₂ * R n u - T1 n (y n) u ≤ T2 n (y n) u := hn u hu.1
    have h2 : 1 / ((J : ℝ) + 1) ≤ c₁ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hc₁] at hJ1
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (le_max_right (I n u) 0)
    have h4 := mul_le_mul_of_nonneg_right hJ3 (hR0 n u)
    linarith)
  refine ⟨1 / ((J : ℝ) + 1), J, J, by positivity, Nat.cast_nonneg _, ?_⟩
  filter_upwards [hJ, hS] with n hn hSn u hu
  have hint : Integrable (fun ω => S n u ω * P.f0 ω) := by
    obtain ⟨g₁, g₂, Bw, B, c, vβ, v, m, o, -, -, -, -, -, -, -, -, -, h10, -⟩ := hSn u hu
    exact h10
  by_contra hcon
  refine hn ⟨u, ⟨hu, hint⟩, ?_⟩
  have hI := mul_le_mul_of_nonneg_left (le_max_left (I n u) 0) (by positivity : (0 : ℝ) ≤ 1 / ((J : ℝ) + 1))
  have hc' := not_le.1 hcon
  refine lt_of_lt_of_le hc' ?_
  show 1 / ((J : ℝ) + 1) * I n u - J - J * R n u - T1 n (xd n) u ≤ _
  linarith

end NlBetaFamily

end MLEJets.NlBeta
