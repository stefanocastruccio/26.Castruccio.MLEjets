import MLEJets.Part2PaperF
import MLEJets.NlPbConcrete

/-!
# `gd-ass:boundary` (score part) for the family's scores, from `ass:nlnondeg` (`prop:nlboundary`)

Paper: `supp/part2.tex`, Proposition `prop:nlboundary` (l.120-123): "Let Assumption `ass:nlnondeg` hold with a
coordinate `J` of order `γ_J = d/2` such that `|ω|^ds_J² → A`, all other jet coordinates of order `γ_a < d/2`".

* `bSqP_ge_pow`: `b_γ(K)² ≥ c_γK^{d-2γ}` for large `K` (`0 ≤ γ < d/2`), with `c_γ ≥ 2^{-d}V_d/(2d)`.
* **`boundaryScoreAss_of_nl`**: `BoundaryScoreAss d q J s γ A` for `s_b = ∂_{θ_b}ℓ_{θ₀,η₀}`, from the pieces of
  `ass:nlnondeg` at `η₀` (differentiable scores, gradient bound, `hbl`, the Gram bound `hgr`), the score bound
  `b1` of the family, the orders `2γ_J = d`, `2γ_a < d` (`a ≠ J`) and the paper's two-sided limit
  `|ω|^ds_J² → A`. The field `blow` comes from `hbl`, the normalised Gram field from `hgr` and
  `b_a(K)² ≤ 2∫_{1≤|ω|≤K}s_a²` eventually.
* `boundaryScoreAss_of_nlNondegAt`: the same from `NlNondegAt η₀`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `b_γ(K)² ≥ 2^{-d}V_d/(2d)·K^{d-2γ}` for large `K`, `0 ≤ γ < d/2`. -/
lemma bSqP_ge_pow (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < d) :
    ∀ᶠ K : ℝ in atTop, (2 : ℝ) ^ (-(d : ℝ)) * Vd d / (2 * d) * K ^ ((d : ℝ) - 2 * γ) ≤ bSqP d γ K := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set e : ℝ := (d : ℝ) - 2 * γ
  have he : 0 < e := by simp only [e]; linarith
  have hed : e ≤ d := by simp only [e]; linarith
  have hV := Vd_pos hd
  filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop 2, eventually_ge_atTop (1 : ℝ)] with K hK2 hK1
  have h := bSq_wpow_ge (volume : Measure E) hγ (by rw [finrank_euclideanSpace_fin]; exact hγd) hK1
  rw [finrank_euclideanSpace_fin, Real.one_rpow] at h
  rw [bSqP_eq]
  refine le_trans ?_ h
  have h2 : (2 : ℝ) ^ (-(d : ℝ)) ≤ 2 ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hVd : Vd d = (d : ℝ) * (volume : Measure E).real (ball (0 : E) 1) := rfl
  rw [← hVd]
  have h3 : Vd d / (2 * d) * K ^ e ≤ Vd d * ((K ^ e - 1) / e) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hV.le
    rw [div_le_div_iff₀ (by positivity) he]
    have : K ^ e ≤ 2 * (K ^ e - 1) := by linarith
    calc K ^ e * e ≤ K ^ e * d := mul_le_mul_of_nonneg_left hed (by positivity)
      _ ≤ 2 * (K ^ e - 1) * d := mul_le_mul_of_nonneg_right this hd0.le
      _ = (K ^ e - 1) * (2 * d) := by ring
  have h4 : 0 ≤ Vd d / (2 * d) * K ^ e := by positivity
  calc (2 : ℝ) ^ (-(d : ℝ)) * Vd d / (2 * d) * K ^ e = 2 ^ (-(d : ℝ)) * (Vd d / (2 * d) * K ^ e) := by ring
    _ ≤ 2 ^ (-(2 * γ)) * (Vd d * ((K ^ e - 1) / e)) :=
        mul_le_mul h2 h3 h4 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **`gd-ass:boundary` (score part) for the family's scores** from `ass:nlnondeg` at `η₀`, the bound `b1`, the
orders (`2γ_J = d`, `2γ_a < d` for `a ≠ J`) and the paper's two-sided limit `|ω|^ds_J² → A` (`prop:nlboundary`). -/
theorem boundaryScoreAss_of_nl (hd : 0 < d) (J : Fin q) {A : ℝ}
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (hγJ : 2 * P.γ J = d) (hγa : ∀ a, a ≠ J → 2 * P.γ a < d)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) :
    BoundaryScoreAss d q J (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ A := by
  classical
  set s : Fin q → E → ℝ := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) with hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcont : ∀ b, Continuous (s b) := fun b => (hdiff b).continuous
  have hwle : ∀ b (ω : E), wP (P.γ b) ω ≤ 1 := fun b ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg b])
  have hsb : ∀ b ω, |s b ω| ≤ P.Cℓ := fun b ω =>
    (P.Dℓ_le_wP b ω).trans (by have := wP_nonneg (P.γ b) ω; nlinarith [hwle b ω, P.Cℓ_nonneg])
  have hint : ∀ b (S : Set E), IsCompact S → IntegrableOn (fun ω => s b ω ^ 2) S := fun b S hS =>
    ((hcont b).pow 2).continuousOn.integrableOn_compact hS
  have hnn : ∀ b (ω : E), 0 ≤ s b ω ^ 2 := fun b ω => sq_nonneg _
  -- `b_a(K)² = ∫_{|ω|≤K} s_a²`
  have hbP : ∀ b K, bPaper s b K ^ 2 = ∫ ω in closedBall (0 : E) K, s b ω ^ 2 := fun b K => by
    unfold bPaper
    exact Real.sq_sqrt (setIntegral_nonneg measurableSet_closedBall fun ω _ => hnn b ω)
  have hset : ∀ K : ℝ, (closedBall (0 : E) K) = closedAnnulus 0 K := fun K => by
    ext ω; simp [closedAnnulus, mem_closedBall, dist_zero_right]
  -- `∫_{1≤|ω|≤K} s_a² ≤ ∫_{|ω|≤K} s_a²`
  have hann_le : ∀ b K, (∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2) ≤ bPaper s b K ^ 2 := fun b K => by
    rw [hbP]
    exact setIntegral_mono_set (hint b _ (isCompact_closedBall 0 K)) (Eventually.of_forall (hnn b))
      (Eventually.of_forall fun ω hω => (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) K))
  -- `∫_{|ω|≤K} s_a² ≤ Q_a + ∫_{1≤|ω|≤K} s_a²`
  set Qb : Fin q → ℝ := fun b => ∫ ω in (closedAnnulus 0 1 : Set E), s b ω ^ 2
  have hball_le : ∀ b K, 1 ≤ K → bPaper s b K ^ 2 ≤ Qb b + ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2 :=
    fun b K hK => by
      rw [hbP, hset]
      exact setIntegral_closedAnnulus_split_le volume (hnn b)
        (by rw [← hset]; exact hint b _ (isCompact_closedBall 0 K)) zero_le_one hK
  obtain ⟨cb, hcb, hbl'⟩ := hbl
  obtain ⟨lam, hlam, hgr'⟩ := hgr
  -- `∫_{1≤|ω|≤K} s_a² → ∞` for every `a`
  have hdiv : ∀ b, Tendsto (fun K => ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2) atTop atTop := fun b => by
    have hγd : 2 * P.γ b ≤ d := by
      by_cases hb : b = J
      · subst hb; rw [hγJ]
      · exact (hγa b hb).le
    refine tendsto_atTop_mono' atTop ?_ ((bSqP_tendsto_atTop hd (P.γ_nonneg b) hγd).const_mul_atTop hcb)
    filter_upwards [hbl'] with K hK
    rw [bSqP_eq]; exact hK b
  refine
    { diff := hdiff
      bdd := ⟨P.Cℓ, hsb⟩
      γJ := by linarith
      γa := fun a ha => ⟨P.γ_nonneg a, by linarith [hγa a ha]⟩
      grad := hgrad
      limJ := hlim
      env := ⟨P.Cℓ, fun a _ ω => P.Dℓ_le_wP a ω⟩
      blow := ?_
      gram := ?_ }
  · -- `c K^{d/2-γ_a} ≤ b_a(K)`
    set c2 : ℝ := cb * ((2 : ℝ) ^ (-(d : ℝ)) * Vd d / (2 * d))
    have hV := Vd_pos hd
    have hc2 : 0 < c2 := by positivity
    refine ⟨Real.sqrt c2, Real.sqrt_pos.2 hc2, ?_⟩
    have hev : ∀ᶠ K : ℝ in atTop, ∀ a, a ≠ J →
        (2 : ℝ) ^ (-(d : ℝ)) * Vd d / (2 * d) * K ^ ((d : ℝ) - 2 * P.γ a) ≤ bSqP d (P.γ a) K := by
      refine eventually_all.2 fun a => ?_
      by_cases ha : a = J
      · exact Eventually.of_forall fun _ h => (h ha).elim
      · filter_upwards [bSqP_ge_pow hd (P.γ_nonneg a) (hγa a ha)] with K hK _ using hK
    filter_upwards [hev, hbl', eventually_gt_atTop (0 : ℝ)] with K hK hb hK0 a ha
    have h1 : c2 * K ^ ((d : ℝ) - 2 * P.γ a) ≤ bPaper s a K ^ 2 := by
      refine le_trans ?_ (hann_le a K)
      have := mul_le_mul_of_nonneg_left (hK a ha) hcb.le
      rw [bSqP_eq] at this
      calc c2 * K ^ ((d : ℝ) - 2 * P.γ a) = cb * ((2 : ℝ) ^ (-(d : ℝ)) * Vd d / (2 * d) *
            K ^ ((d : ℝ) - 2 * P.γ a)) := by simp only [c2]; ring
        _ ≤ _ := this.trans (hb a)
    have hbnn : 0 ≤ bPaper s a K := Real.sqrt_nonneg _
    have e : Real.sqrt c2 * K ^ ((d : ℝ) / 2 - P.γ a) = Real.sqrt (c2 * K ^ ((d : ℝ) - 2 * P.γ a)) := by
      have et : K ^ ((d : ℝ) - 2 * P.γ a) = (K ^ ((d : ℝ) / 2 - P.γ a)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; congr 1; push_cast; ring
      rw [et, Real.sqrt_mul hc2.le, Real.sqrt_sq (by positivity)]
    rw [e, ← Real.sqrt_sq hbnn]
    exact Real.sqrt_le_sqrt h1
  · -- the normalised Gram matrix
    refine ⟨lam / 2, by positivity, ?_⟩
    have hbig : ∀ᶠ K : ℝ in atTop, ∀ b, Qb b ≤ ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2 :=
      eventually_all.2 fun b => (hdiv b).eventually_ge_atTop _
    have hpos : ∀ᶠ K : ℝ in atTop, ∀ b, 0 < ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2 :=
      eventually_all.2 fun b => (hdiv b).eventually_gt_atTop 0
    filter_upwards [hgr', hbig, hpos, eventually_ge_atTop (1 : ℝ)] with K hg hQ hp hK1 x
    set I : Fin q → ℝ := fun b => ∫ ω in (closedAnnulus 1 K : Set E), s b ω ^ 2
    have hbpos : ∀ b, 0 < bPaper s b K ^ 2 := fun b => (hp b).trans_le (hann_le b K)
    have hb2 : ∀ b, bPaper s b K ^ 2 ≤ 2 * I b := fun b => by
      have := hball_le b K hK1; have := hQ b; simp only [I]; linarith
    set vj : Fin q → ℝ := fun b => if h : b = J then 0 else x ⟨b, h⟩ / bPaper s b K
    have hsum : ∀ (f : Fin q → ℝ), (∀ b, b = J → f b = 0) →
        ∑ b, f b = ∑ i : {i : Fin q // i ≠ J}, f i := fun f hf => by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun b => b ≠ J) f]
      have : ∑ i : {i : Fin q // ¬ i ≠ J}, f i = 0 :=
        Finset.sum_eq_zero fun i _ => hf i (not_not.1 i.2)
      rw [this, add_zero]
    have hvi : ∀ i : {i : Fin q // i ≠ J}, vj i = x i / bPaper s i K := fun i => by
      simp only [vj, dite_eq_right i.2]
    have hfun : ∀ ω, ∑ b, vj b * s b ω = ∑ i : {i : Fin q // i ≠ J}, x i * (s i ω / bPaper s i K) :=
      fun ω => by
        rw [hsum (fun b => vj b * s b ω) (fun b hb => by simp [vj, hb])]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvi]; ring
    have hlhs : ∑ b, vj b ^ 2 * I b = ∑ i : {i : Fin q // i ≠ J}, x i ^ 2 * (I i / bPaper s i K ^ 2) := by
      rw [hsum (fun b => vj b ^ 2 * I b) (fun b hb => by simp [vj, hb])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvi]; ring
    have hg' : lam * ∑ b, vj b ^ 2 * I b ≤ ∫ ω in (closedAnnulus 1 K : Set E),
        (∑ i : {i : Fin q // i ≠ J}, x i * (s i ω / bPaper s i K)) ^ 2 := by
      have h0 := hg vj
      have e2 : (fun ω => (∑ i : {i : Fin q // i ≠ J}, x i * (s i ω / bPaper s i K)) ^ 2) =
          fun ω => (∑ b, vj b * s b ω) ^ 2 := funext fun ω => by rw [hfun]
      rw [e2]; exact h0
    refine le_trans ?_ hg'
    rw [hlhs, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr : 1 / 2 ≤ I i / bPaper s i K ^ 2 := by
      rw [le_div_iff₀ (hbpos i)]; linarith [hb2 i]
    have := mul_le_mul_of_nonneg_left hr (sq_nonneg (x i))
    rw [← sq]
    nlinarith

/-- `boundaryScoreAss_of_nl` from `NlNondegAt η₀`. -/
theorem boundaryScoreAss_of_nlNondegAt (hd : 0 < d) (J : Fin q) {A : ℝ} (hnd : P.NlNondegAt P.η0)
    (hγJ : 2 * P.γ J = d) (hγa : ∀ a, a ≠ J → 2 * P.γ a < d)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) :
    BoundaryScoreAss d q J (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ A := by
  obtain ⟨-, hdiff, hgrad, hbl, hgr⟩ := hnd
  exact P.boundaryScoreAss_of_nl hd J hdiff hgrad hbl hgr hγJ hγa hlim

end MLEJets.Bridge.P1ScoreFamily
