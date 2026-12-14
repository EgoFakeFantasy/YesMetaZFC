import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorTable

/-! # 颜色条件的初始层

任一合规库存都在其真实坍塌中给出相同的原基谓词 B。
初始层直接用 B 作附加谓词的解释，并无“j 属于 K”前提。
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

include hw lim ob ly kc ac rel ld rs in
theoremₛ Dj_color_table_d.level_l (tab : Dj_color_table_d k ω κ A L δ Y j hs U T F m) :
    Dj_bounded_map_d C T m ∧ Dj_frame_d k κ C δ T m ∧ Rd_entry_d A B m ∧
      (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      Ra_level_d B T ∧ ∃ e L₀, ∃ src : Spred_d I e C A L₀, ∃ d₀ R₀,
      ∃ dst : Spred_d I d₀ T B R₀, Spred_s1map_d I e L₀ d₀ R₀ m src.1 dst.1 ∧
        Dj_table_push_d k src dst m := by
  have real := tab.real
  have choice := tab.choice
  have main := tab.main
  obtain_dep ⟨g,gu,same⟩ := tab.id
  have id i x (ix : Rd_entry_d i x g) : i = x :=
    (fn0_function_l k (real.functions _ gu)).1.2 i i x
      (same _ ((real.functions _ gu).bound_l ix).1) ix
  obtain ⟨move,coords⟩ := real.id_value_l Z main gu id choice kc lim.1 ld.1
  have frame : Dj_frame_d k κ C δ T m :=
    ⟨move,real.principal_inj_l Z main,(ja_value_closed_l K ob ly).1,
      fun d c => real.principal_delta_l Z main choice d c,fun _ h => ja_separation_l Z ob ly h,
      fun φ ρ => ja_uniform_l Z ob ly kc kc φ ρ⟩
  have agree u v (ux : M.mem u C) (b : Ra_bounded_d κ u) (uv : Rd_entry_d u v j) :
      Rd_entry_d u v m := by
    rcases b with h | h
    · exact real.id_subset_l Z main choice gu id coords frame ux h uv
    exact real.id_relation_l Z main choice gu id coords frame ux h uv
  have bound : Ra_bounded_d κ A := .inr (by
    intro x xr
    obtain_dep ⟨i,t,it⟩ := rel.1 x xr
    have ht := rel.2 i t ⟨x,it,xr⟩
    exact ⟨i,ht.1,t,ht.2,it⟩)
  have sv := agree A B ac bound rs
  obtain_dep ⟨e,L₀,base⟩ := spred_exists_l I Z ⟨κ,kc⟩ ((ja_value_trans_l K ly) _ ac)
  obtain_dep ⟨e',R₀,dst⟩ := spred_exists_l I Z ⟨δ,(main.1.bound_l frame.move).2⟩
    ((real.trans_l Z) _ (main.1.bound_l sv).2)
  have pick : Dj_table_uniform_d k base κ U := tab.base base
  have rows : Dj_table_match_d k base dst κ δ U F :=
    fun {_ _} d₁ c₁ {_} x h hu η rep => real.pred_row_l Z ly base choice main sv dst d₁ c₁ x h hu η rep
  have h : Dj_bounded_map_d C T m :=
    ⟨ja_value_trans_l K ly,real.trans_l Z,main.1,fun d c => real.principal_delta_l Z main choice d c⟩
  exact ⟨h,frame,sv,agree,rows.level_l Z real main pick hw ob ly sv,
    e,L₀,base,e',R₀,dst,rows.elementary_l Z real main,rows.push_l Z real main pick⟩

include hw ke le ll lim s kd ob ly kc ac cc rel ld rs in
theoremₛ Dj_color_guard_d.origin_l (src : Spred_d I d C A R) (cb : Dj_core_d k ω B) :
    Dj_color_guard_d k ω κ A L δ j d C A := by
  intro U input T F raw
  obtain_dep ⟨m,tab⟩ := input.table_l Z (hs := src) hw ke le ll lim s kd ob ly kc ac cc raw
  obtain ⟨_,_,sv,_⟩ := tab.level_l Z hw lim ob ly kc ac rel ld rs
  exact ⟨B,cb,(tab.real.trans_l Z) _ (tab.main.1.bound_l sv).2,tab.real.color_l Z tab.main sv⟩

end YesMetaZFC.SetTheory.InnerModel
