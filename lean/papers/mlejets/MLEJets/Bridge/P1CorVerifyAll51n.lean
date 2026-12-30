import MLEJets.Bridge.P1CorVerifyAll51k
import MLEJets.Bridge.P1PropQumle51nGen
import MLEJets.Bridge.P1PropQumle51nD1
import MLEJets.Bridge.P1PropQumle51n
import MLEJets.NlBetaQuD3
import MLEJets.Bridge.P1PropQumle51nKnown
import MLEJets.Bridge.L2TailHSBaseL4
import MLEJets.Bridge.P1TruncTailEta0
import MLEJets.Bridge.P1PropQumle51nFull
import MLEJets.Bridge.P1PropQumle51nWitness
import MLEJets.NlBetaQuLikThm
import MLEJets.Bridge.P1PropQumle51nLK
import MLEJets.Bridge.P1PropQumle51nR0
import MLEJets.Bridge.P1PropQumle51nWitnessFull
import MLEJets.NlBetaQuC3

/-!
# summary of `cor:verify` (a)–(d) at paper level

`cor_verify_all_51n`: `cor_verify_all_51k` (cor:verify (a) leading/boundary coefficients, (b) periodic designs,
(c) grids, (d) quasi-uniform designs with known and unknown smoothness, and the `prop:qumle` results of rounds
51i/51k) ∧ the round-51n results on the last claim of (d) (`prop:qumle`):

* `likD1Eta0_of_cov`: `thm:lk-main`(d1) with `η₀ ∈ H₁` for a Gaussian experiment from (d3), Step 1, Step 2;
* `prop_qumle_paper_51n`: `prop:qumle` (both claims, general `H`, `η₀ ∈ H₁`) with the named likelihood input
  reduced to (d3) (`LkD3`), Step 1 (`LkKLMat`), Step 2 (`LkFarChaos`) for the concrete experiment;
* `lkKLMat_repQ_eta0`, `lkD3_repQ_eta0`, `P1CovData.lkFarChaos_tr_eta0`: the three are **proved** when the
  nuisance is known (`H = {η₀}`);
* **`prop_qumle_paper_51n_full`**: `prop:qumle` (both claims) with the nuisance known, **no named input**;
* **`likThm_repQ_eta0`**: `thm:lk-main` (`LikThm`, every part) for the concrete experiment with `H = {η₀}`;
  `likNear_repQ_eta0`, `likD1_repQ_eta0`; `prop_qumle_paper_51n_full_LK`;
* `prop_qumle_paper_51n_r0`: no nuisance coordinate (`r = 0`): both claims for any nonempty `H₁ ⊆ H`;
* `prop_qumle_paper_51n_witness`: the full statement instantiated on the witness `w2fam` and the grid design
  (non-vacuity: every hypothesis discharged);
* `mutContig_p1CovC_eta`, `likC3_repQ`: thm:lk-main(c3) at every nuisance value under the paper's nuisance bound
  `|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ C_ηw_{γ'}`, `2γ' > d` (general `H`);
* `w2_inputs_51n`: its only new hypothesis (the `C²` clause at `η₀`) holds for the witness `w2fam`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`(d) at paper level** (supp/part1.tex l.254-258): quasi-uniform designs, (1) known
smoothness: `ass:info`, `ass:ident` and `thm:main1`(b) (`P1ScoreLocal'.cor_verify_d_paper`, no named input);
(2) unknown smoothness: `ass:info` (`prop:quorders`, `cor_verify_d_paper_unknown`, no named input); (3) maximum
likelihood with unknown smoothness (`prop:qumle`, both claims): with the nuisance known, no named input
(`prop_qumle_paper_51n_full`); with a nuisance set `H ∋ η₀` (`H₁ ∋ η₀`), conditional on (d3), Step 1, Step 2 of
the proof of `thm:lk-main`(d) (`prop_qumle_paper_51n`). -/
theorem cor_verify_d_paper_full_51n :
    (type_of% @MLEJets.Bridge.P1ScoreLocal'.cor_verify_d_paper) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_paper_unknown) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n) :=
  ⟨@MLEJets.Bridge.P1ScoreLocal'.cor_verify_d_paper, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_paper_unknown,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n⟩

/-- **summary** (see the module docstring). -/
theorem cor_verify_all_51n.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51k.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.Bridge.likD1Eta0_of_cov) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_mat) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.lkKLMat_repQ_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.lkD3_repQ_eta0) ∧
      (type_of% @MLEJets.Bridge.L2Rep.tailHSBody_base_L4) ∧
      (type_of% @MLEJets.Bridge.P1CovData.lkFarChaos_tr_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_known) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_known') ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_inputs_51n) ∧
      (type_of% @cor_verify_d_paper_full_51n) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.likThm_repQ_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.likNear_repQ_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.likD1_repQ_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full_LK) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_r0) ∧
      (type_of% @MLEJets.NlBeta.Witness.prop_qumle_paper_51n_witness) ∧
      (type_of% @MLEJets.Bridge.mutContig_of_l2_bdd) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.mutContig_p1CovC_eta) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.likC3_repQ) :=
  ⟨@cor_verify_all_51k, @MLEJets.Bridge.likD1Eta0_of_cov, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_mat, @MLEJets.NlBeta.NlBetaFamily.lkKLMat_repQ_eta0,
    @MLEJets.NlBeta.NlBetaFamily.lkD3_repQ_eta0, @MLEJets.Bridge.L2Rep.tailHSBody_base_L4,
    @MLEJets.Bridge.P1CovData.lkFarChaos_tr_eta0, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_known,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_known', @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full,
    MLEJets.NlBeta.Witness.w2_inputs_51n, cor_verify_d_paper_full_51n,
    @MLEJets.NlBeta.NlBetaFamily.likThm_repQ_eta0, @MLEJets.NlBeta.NlBetaFamily.likNear_repQ_eta0,
    @MLEJets.NlBeta.NlBetaFamily.likD1_repQ_eta0, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_full_LK,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51n_r0, MLEJets.NlBeta.Witness.prop_qumle_paper_51n_witness,
    @MLEJets.Bridge.mutContig_of_l2_bdd, @MLEJets.NlBeta.NlBetaFamily.mutContig_p1CovC_eta,
    @MLEJets.NlBeta.NlBetaFamily.likC3_repQ⟩

end MLEJets.Bridge
