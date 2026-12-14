import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorOrigin

/-! # 颜色条件给出终点所需的实际长幂

在当前投影尚高于 κ 时，直接库存具有内部长良基性。
从颜色条件提取附加谓词的 K 解释，同一张常值图同时传递
原基和附加谓词的 Σ₁ 真值与带参数的 Π₂ 实例。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A η L δ Y j B d C Q R U T F m β : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {hs : Spred_d I d C Q R}

variable (hw : M.IsOmega ω) (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (lim : M.IsLimitOrdinal κ)
  (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
  (ob : M.IsOrdinal β) (ly : Ja_value_d A β C) (kc : M.mem κ C)
  (ac : M.mem A C) (cc : Dj_core_d k ω C) (raw : Dj_ext_raw_d k κ δ j U T F)

variable (rel : M.IsSetRelationOn I A κ) (ld : M.IsLimitOrdinal δ) (rs : Rd_entry_d A B j)

include hw ke le ll lim s kd ob ly kc ac cc raw rel ld rs

theoremₛ Dj_color_guard_d.active_l (inc : M.MemberSubset L C)
    (guard : Dj_color_guard_d k ω κ A L δ j d C Q)
    (input : Dj_color_input_d k ω κ A L d C Q U) :
    ∃ m S e V, ∃ dst : Spred_d I e T S V, Dj_color_table_d k ω κ A L δ Y j hs U T F m ∧
    Dj_core_d k ω S ∧ Dj_table_color_d δ j U F Q S ∧
    Spred_s1map_d I d R e V m hs.1 dst.1 ∧ Dj_table_push_d k hs dst m ∧
    Dj_bounded_map_d C T m ∧ Dj_frame_d k κ C δ T m ∧ Rd_entry_d A B m ∧
      (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      Ra_level_d B T ∧ ∃ e L₀, ∃ src : Spred_d I e C A L₀, ∃ d₀ R₀,
      ∃ dst : Spred_d I d₀ T B R₀, Spred_s1map_d I e L₀ d₀ R₀ m src.1 dst.1 ∧
        Dj_table_push_d k src dst m := by
  obtain_dep ⟨m,tab⟩ := input.table_l Z (hs := hs) hw ke le ll lim s kd ob ly kc ac cc raw
  obtain_dep ⟨S,cs,st,col⟩ := guard U input T F raw
  have w := tab.level_l Z hw lim ob ly kc ac rel ld rs
  obtain_dep ⟨e,V,dst⟩ := spred_exists_l I Z ⟨δ,(tab.main.1.bound_l w.2.1.move).2⟩ st
  obtain_dep ⟨g,gu,same⟩ := tab.id
  obtain ⟨elem,push⟩ := tab.real.colored_transfer_l Z (src := hs) (dst := dst) tab.pick tab.trc
    inc ((ja_value_trans_l K ly) _ kc) gu same tab.main (ja_value_trans_l K ly) tab.choice col
  exact ⟨m,S,e,V,dst,tab,cs,col,elem,push,w⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A η L δ Y j B d C Q R U T F m β : M.Domain}
variable (C₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C₀
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {hs : Spred_d I d C Q R}

variable (hw : M.IsOmega ω) (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (lim : M.IsLimitOrdinal κ)
  (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
  (ob : M.IsOrdinal β) (ly : Ja_value_d A β C) (kc : M.mem κ C)
  (ac : M.mem A C) (cc : Dj_core_d k ω C)
variable (rel : M.IsSetRelationOn I A κ) (ld : M.IsLimitOrdinal δ) (rs : Rd_entry_d A B j)

include hw ke le ll lim s kd ob ly kc ac cc rel ld rs

theoremₛ Dj_color_guard_d.terminal_l (guard : Dj_color_guard_d k ω κ A L δ j d C Q)
    (src : Dj_color_source_d k ω κ A L d C Q)
    (wf : Dj_long_wf_d k ω κ j δ) :
    ∃ U T F m S e V, ∃ dst : Spred_d I e T S V, Dj_color_table_d k ω κ A L δ Y j hs U T F m ∧
    Dj_core_d k ω S ∧ Dj_table_color_d δ j U F Q S ∧
    Spred_s1map_d I d R e V m hs.1 dst.1 ∧ Dj_table_push_d k hs dst m ∧
    Dj_bounded_map_d C T m ∧ Dj_frame_d k κ C δ T m ∧ Rd_entry_d A B m ∧
      (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      Ra_level_d B T ∧ ∃ e L₀, ∃ src : Spred_d I e C A L₀, ∃ d₀ R₀,
      ∃ dst : Spred_d I d₀ T B R₀, Spred_s1map_d I e L₀ d₀ R₀ m src.1 dst.1 ∧
        Dj_table_push_d k src dst m := by
  have am : Ra_closed_d Q C := ⟨(ja_value_closed_l K ob ly).1,src.2.2.1⟩
  obtain_dep ⟨U,pool⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := d) (X := C)
  obtain_dep ⟨T,F,raw⟩ := wf.amen_raw_l C₀ hw ob ly hs am cc src.2.2.2.2.1 kc pool
  exact ⟨U,T,F,guard.active_l Z (hs := hs) hw ke le ll lim s kd ob ly kc ac cc raw rel ld rs
    src.2.2.2.2.2.2.1 (.inl ⟨src,pool⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
