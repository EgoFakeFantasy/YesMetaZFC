import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandUniform

/-! # 混合库存的真实主图与两种谓词的统一化 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
structure Dj_band_table_d (k : M.Models KP) (κ A L δ Y j : M.Domain)
    {d C Q R : M.Domain} (hs : Spred_d (kp_pair_l k) d C Q R) (U T F m : M.Domain) : Prop where
  real : Dj_real_d k κ L δ δ Y j C U T F
  choice : Dj_choice_d κ L U
  main : Dj_principal_d κ δ C U T F m
  part : Dj_band_select_d k hs κ U
  id : ∃ g, M.mem g U ∧ ∀ i, M.mem i κ → Rd_entry_d i i g
  trc : Dj_table_trace_d k hs κ L U
  pick : Dj_table_uniform_d k hs κ U
  base : ∀ {a V} (src : Spred_d (kp_pair_l k) a C A V), Dj_table_uniform_d k src κ U

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P ρ b : M.Domain}
variable (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
  (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
  (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
  (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
  (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
  (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
  (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1


include hw lim lx xe xh ke oa lh src amen ah in
theoremₛ Dj_band_pool_d.band_constant_l (pool : Dj_band_pool_d k ω κ η c H E G)
    {v} (vh : M.mem v H) : ∃ f, M.mem f G ∧ Rs_const_d κ v f := by
  have kx := ja_value_ordinals_l K lim.1 lx κ ke
  obtain_dep ⟨e,ex,fe,ei⟩ := lx.band_ident_l Z lim.1 kx
  have sk := ja_value_trans_l K lh κ (xh κ kx)
  obtain_dep ⟨U,sp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := H)
  obtain_dep ⟨u,uu,con⟩ := sp.amen_constant_l Z hw oa lh src amen ah sk vh
  obtain_dep ⟨f,fg,co⟩ := pool.band_column_l Z ke (xe e ex) fe sp uu
  exact ⟨f,fg, fun i ik => (co.value_l fe ((sp _).mp uu).1 (ei i ik)).mpr (con i ik)⟩

include hw fr lim lx ht xe xh ke oa lh src amen ah proj low old in
theoremₛ Dj_band_pool_d.band_table_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (kl : M.IsLimitOrdinal κ) (kd : M.mem κ δ) (raw : Dj_ext_raw_d k κ δ j G T L) :
    ∃ m, Dj_band_table_d k κ A E δ F j src G T L m := by
  obtain ⟨ex,project,diff⟩ := pool.band_extender_l Z hw fr lim lx ht xe xh ke oa lh src amen ah
    proj low old kl kd
  have real : Dj_real_d k κ E δ δ F j H G T L := ⟨ex,project,diff,raw⟩
  have part : Dj_band_select_d k src κ G := pool.band_conditional_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low
  have trc : Dj_table_trace_d k src κ E G := pool.band_trace_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low old
  have choice := real.band_choice_l Z (src := src) part trc (ja_value_trans_l K lh)
  have con v (vh : M.mem v H) := pool.band_constant_l Z hw lim lx xe xh ke oa lh src amen ah vh
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z con
  have kx := ja_value_ordinals_l K lim.1 lx κ ke
  obtain_dep ⟨e,ex,fe,ei⟩ := lx.band_ident_l Z lim.1 kx
  have eg := pool.band_small_l Z hw oa lh src amen ah ke (ja_value_trans_l K lh κ (xh κ kx)) (xe e ex) fe
  exact ⟨m,real,choice,main,part,⟨e,eg,ei⟩,trc,
    pool.band_pick_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low,
    fun base => part.band_uniform_l Z lh ah src base con⟩

end YesMetaZFC.SetTheory.InnerModel
