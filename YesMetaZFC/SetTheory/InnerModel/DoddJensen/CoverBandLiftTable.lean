import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLiftId

/-! # 任意一层非核心图上的解码库存坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {P G C : M.Domain}
variable {src : Spred_d I c H P R} {dst : Spred_d I d C Q S}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
local_alias "Tgt" => smdl_structure_l I (R := S) dst.1.2.1
local_alias "X₀" => {x // M.mem x H}
local_alias "Y₀" => {y // M.mem y C}
variable (dec : Dj_band_read_d k src dst D F)
  (fn : ∀ g, M.mem g G → Fn0_d κ H g)
  (chart : ∀ h, M.mem h U ↔ Fn0_d κ C h ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i κ → ∃ y, M.mem y C ∧ ∃ x, M.mem x H ∧
      Rd_entry_d i y h ∧ Rd_entry_d i x g ∧ Rd_entry_d x y F)

include dec fn chart

variable (con : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g)
include con

variable (proj : Dj_projectable_d κ E H G)
  (trc : Dj_table_trace_d k src κ E G)
  (part : Dj_band_select_d k src κ G)
  (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ Y j) (kd : M.mem κ δ)
  (kl : M.IsLimitOrdinal κ) (oe : M.IsOrdinal η)
  (lx : Ja_value_d A η X) (xe : M.MemberSubset X E) (ke : M.mem κ η)
  (ly : Ja_value_d B β C)

include proj trc part hw fr kd kl oe lx xe ke ly

/-- 不需要上层代表库的良基性来构造参与比较的全部二元关系。 -/
theoremₛ Dj_band_read_d.band_lift_ext_l :
    Dj_ext_d k κ E δ δ Y j C U ∧ Dj_projectable_d κ E C U ∧ Dj_distinguish_d U := by
  obtain ⟨_,project,test,_,pick⟩ := dec.band_lift_l Z fn chart con proj trc part
  have fn' u (uu : M.mem u U) := ((chart u).mp uu).1
  obtain_dep ⟨p,q,px,qx,fp,fq,onto⟩ :=
    ja_coordinates_l Z hw oe lx kl (ja_value_ordinals_l K oe lx κ ke)
  have tr := ja_value_trans_l K ly
  exact ⟨test.band_ext_l Z fn' fr tr project (xe p px) (xe q qx) fp fq onto kd,
    project,pick.band_separate_l Z fn' tr⟩

/-- 给定确切库存的原始坍塌才构造主图；不以低层的坍塌替代高层。 -/
theoremₛ Dj_band_read_d.band_lift_table_l
    (id₀ : ∃ h, M.mem h G ∧ ∀ i, M.mem i κ → Rd_entry_d i i h)
    (kc : M.MemberSubset κ C) (idx : Dj_name_index_d k src κ D F)
    (bc : M.mem B C) (raw : Dj_ext_raw_d k κ δ j U T L) :
    ∃ m, Dj_band_table_d k κ B E δ Y j dst U T L m := by
  obtain ⟨ex,project,diff⟩ :=
    dec.band_lift_ext_l Z fn chart con proj trc part hw fr kd kl oe lx xe ke ly
  have real : Dj_real_d k κ E δ δ Y j C U T L := ⟨ex,project,diff,raw⟩
  have sel : Dj_band_select_d k dst κ U := dec.band_lift_select_l Z fn chart con part
  have test : Dj_table_trace_d k dst κ E U := dec.band_lift_trace_l Z fn chart con trc
  have const := dec.band_constants_l Z fn chart con
  have choice := real.band_choice_l Z (src := dst) sel test (ja_value_trans_l K ly)
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z const
  have idx' := dec.band_lift_identity_l Z fn chart con part id₀ kc idx
  exact ⟨m,real,choice,main,sel,idx',test,sel.band_pick_l Z dst,
    fun base => sel.band_uniform_l Z ly bc dst base const⟩

end YesMetaZFC.SetTheory.InnerModel
