import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowPull

/-! # 只检验高层两列无下降，同时得到两层实际表、图限制和窗口同像 -/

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
  (chart : ∀ h, M.mem h U ↔ Fn0_d κ C h ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i κ → ∃ y, M.mem y C ∧ ∃ x, M.mem x H ∧
      Rd_entry_d i y h ∧ Rd_entry_d i x g ∧ Rd_entry_d x y F)

include dec chart

variable {ρ : M.Domain}

/-- 只需要高层 U 的无下降，无需任何低域上的坍塌假设。 -/
theoremₛ Dj_band_read_d.band_joint_table_l (hw : M.IsOmega ω)
    (fr : Dj_frame_d k κ E δ Y j)
    (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
    (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
    (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
    (amen : Ra_closed_d P H) (ah : M.mem A H)
    (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
    (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
    (pool : Dj_band_pool_d k ω κ η c H E G)
    (kl : M.IsLimitOrdinal κ) (kd : M.mem κ δ)
    (inc : M.MemberSubset H C)
    (graph : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val F))
    (ly : Ja_value_d B β C) (bc : M.mem B C)
    (num : ∀ s, M.mem s η → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f s κ)
    (pred : ∀ x, M.mem x A → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l)
    (raw : Dj_ext_raw_d k κ δ j U T L) :
    ∃ m V W a, Dj_band_table_d k κ B E δ Y j dst U T L m ∧
      Dj_band_table_d k κ A E δ Y j src G V W a ∧ M.MemberSubset V T ∧
      (∀ g, M.mem g G → ∀ ξ, M.mem ξ δ → ∀ x,
        Dj_realize_d W g ξ x ↔ Dj_realize_d L g ξ x) ∧
      (∀ x y, Rd_entry_d x y a ↔ M.mem x H ∧ Rd_entry_d x y m) ∧
      ∀ t, M.mem t X → ∀ u, Rd_entry_d t u j → Rd_entry_d t u m := by
  obtain ⟨ex,project,_⟩ := pool.band_extender_l Z hw fr lim lx ht xe xh ke oa lh src amen ah
    proj low old kl kd
  have part : Dj_band_select_d k src κ G :=
    pool.band_conditional_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low
  have trc : Dj_table_trace_d k src κ E G :=
    pool.band_trace_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low old
  have con v (vh : M.mem v H) := pool.band_constant_l Z hw lim lx xe xh ke oa lh src amen ah vh
  have idx : Dj_name_index_d k src κ D F :=
    ⟨_,graph,fun _ _ => ⟨fun xy => ⟨(dec.fn.bound_l xy).1,xy⟩,And.right⟩⟩
  have kx := ja_value_ordinals_l K lim.1 lx κ ke
  obtain_dep ⟨e,ex',fe,ei⟩ := lx.band_ident_l Z lim.1 kx
  have sk := ja_value_trans_l K lh κ (xh _ kx)
  have eg := pool.band_small_l Z hw oa lh src amen ah ke sk (xe e ex') fe
  obtain_dep ⟨m,tab⟩ := dec.band_lift_table_l Z ex.functions chart con project trc part hw fr kd kl
    lim.1 lx xe ke ly ⟨e,eg,ei⟩ (fun i ik => inc _ (sk i ik)) idx bc raw
  obtain_dep ⟨V,W,a,lt,vt,read,same⟩ := dec.band_pull_table_l Z chart hw lim lx ht xe xh ke
    oa lh amen ah proj low old pool kl kd inc graph tab
  refine ⟨m,V,W,a,tab,lt,vt,read,same,fun t tx u tu => ?_⟩
  exact ((same t u).mp (lt.real.band_unbounded_l Z hw lim lx ht xe xh ke pred oa lh src
    amen ah pool lt.main lt.choice num tx tu)).2

end YesMetaZFC.SetTheory.InnerModel
