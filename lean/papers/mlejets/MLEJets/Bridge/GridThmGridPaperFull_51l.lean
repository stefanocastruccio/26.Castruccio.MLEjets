import MLEJets.Bridge.GridCentNuisJointF_51l
import MLEJets.Bridge.GridCentNuisJointN_51l
import MLEJets.Bridge.GridKunifEtaJoint_51l
import MLEJets.Bridge.GridThmGridPaperAll_51j
import MLEJets.Bridge.GridKunifEtaCounter_51l
import MLEJets.Bridge.GridKunifEtaCounterModel_51l

/-!
# Main-text `thm:grid`: every clause at the paper's level

**`thm_grid_paper_full_51l`** = `thm_grid_paper_all_51j` (every clause of `thm:grid` other than joint maximisation
with unknown smoothness, at the paper's level) ∧ `hKunifEta_of_paper` (G2 from `ass:globalbeta`) ∧ the joint
theorems of thm:jointbeta, which `thm:grid` uses for maximum likelihood with unknown smoothness under
`ass:globalbeta` (supp/outlines.tex l.28–29, supp/part3.tex l.956–962), now with no input outside the paper:
`centNuis_jointbeta{,_reml,_prof}_box_paper_F_51l` (ML / REML / profile ML over `Θb × H₁`, every closed nonempty
`H₁ ⊆ H`), `centNuis_jointbeta{,_reml,_prof}_box_paper_coverage_F_51l` (coverage at the joint estimates),
`centNuis_jointbeta_eta_field_F_51l` (the `η̂` clause); and the same with `ass:globalbeta`'s gradient clause on a
neighbourhood of `Θb × H`, as the paper states it (`paper_thetaPrime_51l`,
`centNuis_jointbeta{,_reml,_prof}_box_paper{,_coverage}_N_51l`, `centNuis_jointbeta_eta_field_N_51l`).

**`thm_jointbeta_joint_reading_51l`**: thm:jointbeta itself with its K(i) hypothesis read for the family
`(ϑ, η) ↦ f_{ϑ,η}` (constants not depending on the parameter; `centAssKiJoint`), no other input:
`hKunifEta_of_joint`, `centNuis_jointbeta{,_reml,_prof}_box_paper{,_coverage}_J_51l`,
`centNuis_jointbeta_eta_field_J_51l`.

**`thm_grid_G2_wording_51l`**: the paper wording point for thm:jointbeta (supp/part3.tex l.775): pointwise K(i) and
the nuisance bounds of Assumption H do not give G2 (scalar: `KunifCounter.kunifEta_counterexample`; a model satisfying
`AssHSU`, `AssH2S` and K(i) at every `η`, Matérn at `η₀`, without G2: `KunifCounter.cm_counterexample`);
`ass:globalbeta`, the hypothesis of `thm:grid`, does (`hKunifEta_of_paper`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, every clause at the paper's level**: no hypothesis outside the paper. -/
theorem thm_grid_paper_full_51l :
    (type_of% @thm_grid_paper_all_51j) ∧
    (type_of% @hKunifEta_of_paper) ∧
    (type_of% @centNuis_jointbeta_box_paper_F_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_F_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_F_51l) ∧
    (type_of% @centNuis_jointbeta_box_paper_coverage_F_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_coverage_F_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_coverage_F_51l) ∧
    (type_of% @centNuis_jointbeta_eta_field_F_51l) ∧
    (type_of% @paper_thetaPrime_51l) ∧
    (type_of% @centNuis_jointbeta_box_paper_N_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_N_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_N_51l) ∧
    (type_of% @centNuis_jointbeta_box_paper_coverage_N_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_coverage_N_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_coverage_N_51l) ∧
    (type_of% @centNuis_jointbeta_eta_field_N_51l) :=
  ⟨thm_grid_paper_all_51j, @hKunifEta_of_paper, @centNuis_jointbeta_box_paper_F_51l,
    @centNuis_jointbeta_reml_box_paper_F_51l, @centNuis_jointbeta_prof_box_paper_F_51l,
    @centNuis_jointbeta_box_paper_coverage_F_51l, @centNuis_jointbeta_reml_box_paper_coverage_F_51l,
    @centNuis_jointbeta_prof_box_paper_coverage_F_51l, @centNuis_jointbeta_eta_field_F_51l, @paper_thetaPrime_51l,
    @centNuis_jointbeta_box_paper_N_51l, @centNuis_jointbeta_reml_box_paper_N_51l,
    @centNuis_jointbeta_prof_box_paper_N_51l, @centNuis_jointbeta_box_paper_coverage_N_51l,
    @centNuis_jointbeta_reml_box_paper_coverage_N_51l, @centNuis_jointbeta_prof_box_paper_coverage_N_51l,
    @centNuis_jointbeta_eta_field_N_51l⟩

/-- **thm:jointbeta with K(i) read for the joint family** (supp/part3.tex l.775): no input outside the paper. -/
theorem thm_jointbeta_joint_reading_51l :
    (type_of% @hKunifEta_of_joint) ∧
    (type_of% @centNuis_jointbeta_box_paper_J_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_J_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_J_51l) ∧
    (type_of% @centNuis_jointbeta_box_paper_coverage_J_51l) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_coverage_J_51l) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_coverage_J_51l) ∧
    (type_of% @centNuis_jointbeta_eta_field_J_51l) :=
  ⟨@hKunifEta_of_joint, @centNuis_jointbeta_box_paper_J_51l, @centNuis_jointbeta_reml_box_paper_J_51l,
    @centNuis_jointbeta_prof_box_paper_J_51l, @centNuis_jointbeta_box_paper_coverage_J_51l,
    @centNuis_jointbeta_reml_box_paper_coverage_J_51l, @centNuis_jointbeta_prof_box_paper_coverage_J_51l,
    @centNuis_jointbeta_eta_field_J_51l⟩

/-- **G2: the paper wording point** (thm:jointbeta l.775 vs its proof l.811–812): G2 follows from `ass:globalbeta`
(the hypothesis of `thm:grid`), but not from K(i) for each `η` together with Assumption H (scalar counterexample). -/
theorem thm_grid_G2_wording_51l :
    (type_of% @hKunifEta_of_paper) ∧ (type_of% @KunifCounter.kunifEta_counterexample) ∧
    (type_of% @KunifCounter.cm_counterexample) :=
  ⟨@hKunifEta_of_paper, KunifCounter.kunifEta_counterexample, KunifCounter.cm_counterexample⟩

end MLEJets.Bridge
