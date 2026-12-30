import MLEJets.Bridge.FarUBlocks
import MLEJets.CorFar

/-!
# `FarBlockData`: reindexing, transport, and the budget along the sequence (`cor:far`(a))

* `FarBlockData.reindex`: data on a finite index type `ι'` (cubes of the cover at one `h`) moved to a fixed index type
  `ι` along an injection (needed since `farDensProb_tendsto_of_blocks` takes one `ι` for all `n`).
* `FarBlockData.congr`: transport along `S₀ = S₀'`, `Sig = Sig'` (identification of the grid covariances `gridSig`
  with the model's `CovData.Sig`).
* `budget_seq_a`: the budget, `κ → ∞` and `log #cubes/κ → 0` along the sequence from the paper's rates of `cor:far`(a)
  (`cor_far_budget_a`), for block data with `δ = 2δ₁`, `δ' = δ₁`, `ε' = 0`.
* `farDensProb_tendsto_grid_a`: the far bound (U2) from such data.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.FarBlocks

open Filter Topology Real Finset

variable {Θ ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} {dim : ℕ} {S₀ : Matrix (Fin dim) (Fin dim) ℝ}
  {Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ} {Θfar : Set Θ}

lemma cA_pos : 0 < cA :=
  mul_pos (by norm_num) (lt_min (by norm_num) (by
    simp only [GaussianLean.zeta]; exact Real.log_pos (Real.one_lt_cosh.2 (by norm_num))))

namespace FarBlockData

/-- **Reindexing** block data along an injection `j : ι' → ι` (`s ↦ s.map j`, all fields read through `invFun j`). -/
def reindex {ι' : Type*} (B : FarBlockData Θ ι' κ' c₀ S₀ Sig Θfar) (j : ι' → ι) (hj : Function.Injective j) :
    FarBlockData Θ ι κ' c₀ S₀ Sig Θfar :=
  haveI : Nonempty ι' := ⟨B.hs.choose⟩
  have hinv : ∀ a, Function.invFun j (j a) = a := Function.leftInverse_invFun hj
  have hmem : ∀ Q ∈ B.s.map ⟨j, hj⟩, Function.invFun j Q ∈ B.s := fun Q hQ => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hQ
    simpa [hinv] using ha
  { s := B.s.map ⟨j, hj⟩
    hs := B.hs.map
    cube := fun Q => B.cube (Function.invFun j Q)
    hcover := fun θ hθ => by
      obtain ⟨a, ha, hθa⟩ := B.hcover θ hθ
      exact ⟨j a, Finset.mem_map_of_mem _ ha, by simpa [hinv] using hθa⟩
    Sm := fun Q => B.Sm (Function.invFun j Q)
    Ssig := fun Q => B.Ssig (Function.invFun j Q)
    Sn := fun Q => B.Sn (Function.invFun j Q)
    hSm := fun Q => B.hSm _
    hSp := fun Q => B.hSp _
    δ := B.δ
    δ' := B.δ'
    ε := B.ε
    ε' := B.ε'
    L := B.L
    hδ0 := B.hδ0
    h0 := B.h0
    h0' := B.h0'
    hε := B.hε
    hbr1 := fun Q hQ => B.hbr1 _ (hmem Q hQ)
    hbr2 := fun Q hQ => B.hbr2 _ (hmem Q hQ)
    hbrδ := fun Q hQ => B.hbrδ _ (hmem Q hQ)
    K := B.K
    xp := fun Q => B.xp (Function.invFun j Q)
    xc := fun Q => B.xc (Function.invFun j Q)
    hδ' := fun Q hQ => B.hδ' _ (hmem Q hQ)
    hsep := fun Q hQ => B.hsep _ (hmem Q hQ)
    bp := fun Q => B.bp (Function.invFun j Q)
    bm := fun Q => B.bm (Function.invFun j Q)
    hplus := fun Q hQ => B.hplus _ (hmem Q hQ)
    hminus := fun Q hQ => B.hminus _ (hmem Q hQ)
    kp := fun Q => B.kp (Function.invFun j Q)
    km := fun Q => B.km (Function.invFun j Q)
    hkp := fun Q hQ => B.hkp _ (hmem Q hQ)
    hkm := fun Q hQ => B.hkm _ (hmem Q hQ)
    hcard := fun Q hQ => B.hcard _ (hmem Q hQ)
    hx := fun Q hQ => B.hx _ (hmem Q hQ) }

@[simp] lemma reindex_s_card {ι' : Type*} (B : FarBlockData Θ ι' κ' c₀ S₀ Sig Θfar) (j : ι' → ι)
    (hj : Function.Injective j) : (B.reindex j hj).s.card = B.s.card := by
  simp [reindex]

@[simp] lemma reindex_kap {ι' : Type*} (B : FarBlockData Θ ι' κ' c₀ S₀ Sig Θfar) (j : ι' → ι)
    (hj : Function.Injective j) : (B.reindex j hj).kap = B.kap := rfl

lemma reindex_budget {ι' : Type*} (B : FarBlockData Θ ι' κ' c₀ S₀ Sig Θfar) (j : ι' → ι)
    (hj : Function.Injective j) : (B.reindex j hj).budget ↔ B.budget := Iff.rfl

/-- **Transport** along `S₀ = S₀'` and `Sig = Sig'`. -/
def congr {S₀' : Matrix (Fin dim) (Fin dim) ℝ} {Sig' : Θ → Matrix (Fin dim) (Fin dim) ℝ}
    (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) (hS : S₀ = S₀') (hSig : Sig = Sig') :
    FarBlockData Θ ι κ' c₀ S₀' Sig' Θfar := hS ▸ hSig ▸ B

lemma congr_fields {S₀' : Matrix (Fin dim) (Fin dim) ℝ} {Sig' : Θ → Matrix (Fin dim) (Fin dim) ℝ}
    (B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar) (hS : S₀ = S₀') (hSig : Sig = Sig') :
    (B.congr hS hSig).s = B.s ∧ (B.congr hS hSig).K = B.K ∧ (B.congr hS hSig).δ = B.δ ∧
      (B.congr hS hSig).δ' = B.δ' ∧ (B.congr hS hSig).ε = B.ε ∧ (B.congr hS hSig).ε' = B.ε' ∧
      (B.congr hS hSig).L = B.L := by
  subst hS; subst hSig; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FarBlockData

/-- **`cor:far`(a), budget for block data** with `δ = 2δ₁`, `δ' = δ₁`, `ε' = 0`, at the paper's rates:
`L → ∞`, `dim ≥ c_n e^L`, `2#𝒦 ≥ c_m dim L^{-2d}`, `2δ₁ = C'c_* L^{-2d-2}`, `ε² ≤ C_ε L^{-8}`,
`#cubes ≤ C_N L^{(2d+3)q}` and `C'c_* ≤ c_A c₀ c_m` (`c_*` small). Then the budget holds eventually, `κ → ∞` and
`log #cubes/κ → 0`. -/
theorem budget_seq_a {dim : ℕ → ℕ} {S₀ : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℝ}
    {Sig : ∀ n, Θ → Matrix (Fin (dim n)) (Fin (dim n)) ℝ} {Θfar : ℕ → Set Θ}
    (B : ∀ n, FarBlockData Θ ι κ' c₀ (S₀ n) (Sig n) (Θfar n)) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {d q : ℕ} (hd : 1 ≤ d) {cn cm C' cs Cε CN : ℝ} (hcn : 0 < cn) (hcm : 0 < cm) (hC'cs : 0 ≤ C' * cs)
    (hCε : 0 ≤ Cε) (hCN : 1 ≤ CN) (hc₀ : 0 < c₀)
    (hLB : ∀ n, (B n).L = L n) (hn : ∀ n, cn * exp (L n) ≤ dim n)
    (hm : ∀ n, cm * dim n * L n ^ (-(2 * d : ℝ)) ≤ 2 * (B n).K.card)
    (hδ : ∀ n, (B n).δ = 2 * (B n).δ') (hδ' : ∀ n, 2 * (B n).δ' = C' * cs * L n ^ (-(2 * d + 2 : ℝ)))
    (hε' : ∀ n, (B n).ε' = 0) (hε : ∀ n, (B n).ε ^ 2 ≤ Cε * L n ^ (-(8 : ℝ)))
    (hN : ∀ᶠ n in atTop, ((B n).s.card : ℝ) ≤ CN * L n ^ ((2 * d + 3) * q : ℝ))
    (hsmall : C' * cs ≤ cA * c₀ * cm) :
    (∀ᶠ n in atTop, (B n).budget) ∧ Tendsto (fun n => (B n).kap) atTop atTop ∧
      Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0) := by
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_a (L := L) (n := fun n => (dim n : ℝ))
    (m := fun n => 2 * ((B n).K.card : ℝ)) (δ := fun n => 2 * (B n).δ') (δ' := fun n => 2 * (B n).δ')
    (εb := fun n => (B n).ε) (N := fun n => CN * L n ^ ((2 * d + 3) * q : ℝ)) hL hd hcn hcm hC'cs hCε hCN
    (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hn hm hδ' hδ' hε (fun _ => rfl) hsmall
  have hkap : ∀ n, (B n).kap = cA * c₀ * (2 * ((B n).K.card : ℝ)) / L n ^ 2 := fun n => by
    simp only [FarBlockData.kap, hLB]
  have hκ' : Tendsto (fun n => (B n).kap) atTop atTop := by simpa only [hkap] using hκ
  refine ⟨?_, hκ', ?_⟩
  · filter_upwards [hb] with n hn'
    unfold FarBlockData.budget
    rw [hkap, hδ, hε', add_zero]
    have h0 : 0 ≤ (B n).δ' := by have := (B n).hδ0; rw [hδ] at this; linarith
    have hK : 0 ≤ 2 * ((B n).K.card : ℝ) := by positivity
    have : cA * (2 * ((B n).K.card : ℝ)) * (B n).δ' ≤ cA * (2 * ((B n).K.card : ℝ)) * (2 * (B n).δ') :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg cA_pos.le hK)
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [hκ'.eventually_gt_atTop 0] with n hn'
      have : (1 : ℝ) ≤ (B n).s.card := by exact_mod_cast (B n).hs.card_pos
      exact div_nonneg (Real.log_nonneg this) hn'.le
    · filter_upwards [hκ'.eventually_gt_atTop 0, hN] with n hn' hNn
      have h1 : (0 : ℝ) < (B n).s.card := by exact_mod_cast (B n).hs.card_pos
      rw [← hkap]
      exact div_le_div_of_nonneg_right (Real.log_le_log h1 hNn) hn'.le

open MLEJets.Bridge in
/-- **The far bound (U2) at the rates of `cor:far`(a)**: block data `B n` for the model `C` (`δ = 2δ₁`, `δ' = δ₁`,
`ε' = 0`) with the paper's rates give `farDensProb C n Aₙ (κₙ/2) → 0` (`budget_seq_a` +
`farDensProb_tendsto_of_blocks`). -/
theorem farDensProb_tendsto_grid_a {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)
    {A : ℕ → Set ((Fin q → ℝ) × N)}
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀) (fun θ => C.Sig n θ.1 θ.2) (A n))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {d q' : ℕ} (hd : 1 ≤ d) {cn cm C' cs Cε CN : ℝ} (hcn : 0 < cn) (hcm : 0 < cm) (hC'cs : 0 ≤ C' * cs)
    (hCε : 0 ≤ Cε) (hCN : 1 ≤ CN) (hc₀ : 0 < c₀)
    (hLB : ∀ n, (B n).L = L n) (hn : ∀ n, cn * exp (L n) ≤ m n)
    (hm : ∀ n, cm * m n * L n ^ (-(2 * d : ℝ)) ≤ 2 * (B n).K.card)
    (hδ : ∀ n, (B n).δ = 2 * (B n).δ') (hδ' : ∀ n, 2 * (B n).δ' = C' * cs * L n ^ (-(2 * d + 2 : ℝ)))
    (hε' : ∀ n, (B n).ε' = 0) (hε : ∀ n, (B n).ε ^ 2 ≤ Cε * L n ^ (-(8 : ℝ)))
    (hN : ∀ᶠ n in atTop, ((B n).s.card : ℝ) ≤ CN * L n ^ ((2 * d + 3) * q' : ℝ))
    (hsmall : C' * cs ≤ cA * c₀ * cm) :
    Tendsto (fun n => farDensProb C n (A n) ((B n).kap / 2)) atTop (𝓝 0) := by
  obtain ⟨hb, hκ, hlog⟩ := budget_seq_a B hL hd hcn hcm hC'cs hCε hCN hc₀ hLB hn hm hδ hδ' hε' hε hN hsmall
  exact farDensProb_tendsto_of_blocks C B hb hκ hlog

end MLEJets.FarBlocks
