import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowMain

/-! # 高层实际坍塌给出的混合低层主图及全窗口同像 -/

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

variable {m ρ : M.Domain}

/-- 由已经形成的高层表恢复同一坍塌的低层表；低域 H 未必包含指标壳 E。 -/
theoremₛ Dj_band_read_d.band_pull_table_l (hw : M.IsOmega ω)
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
    (tab : Dj_band_table_d k κ B E δ Y j dst U T L m) :
    ∃ V W a, Dj_band_table_d k κ A E δ Y j src G V W a ∧ M.MemberSubset V T ∧
      (∀ g, M.mem g G → ∀ ξ, M.mem ξ δ → ∀ x,
        Dj_realize_d W g ξ x ↔ Dj_realize_d L g ξ x) ∧
      (∀ x y, Rd_entry_d x y a ↔ M.mem x H ∧ Rd_entry_d x y m) := by
  have fr : Dj_frame_d k κ E δ Y j := tab.real.toDj_frame_d
  have part : Dj_band_select_d k src κ G := pool.band_conditional_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low
  have con v (vh : M.mem v H) := pool.band_constant_l Z hw lim lx xe xh ke oa lh src amen ah vh
  have fn g (gg : M.mem g G) : Fn0_d κ H g := ((pool g).mp gg).1
  have sub := dec.band_low_rows_l Z fn chart con part graph inc
  have crop f (fu : M.mem f U) := dec.band_low_crop_l Z fn chart con part graph fu
  obtain_dep ⟨V,W,raw,vt,bridge⟩ := tab.real.band_row_raw_l Z (ja_value_trans_l K lh) sub fn crop
  obtain_dep ⟨a,lt⟩ := pool.band_table_l Z hw fr lim lx ht xe xh ke oa lh src amen ah proj low old kl kd raw
  exact ⟨V,W,a,lt,vt,bridge,tab.main.band_row_agree_l Z lt.main inc sub bridge⟩

/-- 混合低库存的全窗口同像，不需要给高层另加窗口编号或投影假设。 -/
theoremₛ Dj_band_read_d.band_high_window_l (hw : M.IsOmega ω)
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
    (tab : Dj_band_table_d k κ B E δ Y j dst U T L m)
    (num : ∀ s, M.mem s η → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f s κ)
    (pred : ∀ x, M.mem x A → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l)
    (tx : M.mem t X) (tu : Rd_entry_d t u j) :
    Rd_entry_d t u m := by
  obtain_dep ⟨_,_,_,lt,_,_,same⟩ := dec.band_pull_table_l Z chart hw lim lx ht xe xh ke
    oa lh amen ah proj low old pool kl kd inc graph tab
  exact ((same t u).mp (lt.real.band_unbounded_l Z hw lim lx ht xe xh ke pred oa lh src
    amen ah pool lt.main lt.choice num tx tu)).2

end YesMetaZFC.SetTheory.InnerModel
