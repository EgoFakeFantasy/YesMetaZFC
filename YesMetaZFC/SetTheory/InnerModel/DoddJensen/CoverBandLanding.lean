import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandTable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaIdentity

/-! # 混合库存的原层像；不在输入中假定 H 含 E -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A η L δ Y j B d C Q R U T F m β : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {hs : Spred_d I d C Q R}

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
  (ob : M.IsOrdinal β) (ly : Ja_value_d A β C) (kc : M.mem κ C)
  (ac : M.mem A C) (ld : M.IsLimitOrdinal δ)

include lim ob ly kc ld in
theoremₛ Dj_band_table_d.band_frame_l (tab : Dj_band_table_d k κ A L δ Y j hs U T F m) :
    Dj_bounded_map_d C T m ∧ Dj_frame_d k κ C δ T m ∧
      (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) := by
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
  exact ⟨⟨ja_value_trans_l K ly,real.trans_l Z,main.1,
    fun d c => real.principal_delta_l Z main choice d c⟩,frame,agree⟩

include hw ob ly kc ac in
theoremₛ Dj_band_table_d.band_landing_l (tab : Dj_band_table_d k κ A L δ Y j hs U T F m)
    (sv : Rd_entry_d A B m) :
    Ra_level_d B T ∧ ∃ e L₀, ∃ src : Spred_d I e C A L₀, ∃ d₀ R₀,
      ∃ dst : Spred_d I d₀ T B R₀, Spred_s1map_d I e L₀ d₀ R₀ m src.1 dst.1 ∧
        Dj_table_push_d k src dst m := by
  have real := tab.real
  have choice := tab.choice
  have main := tab.main
  obtain_dep ⟨v,vt,_⟩ := main.1.2.1 κ kc
  obtain_dep ⟨e,L₀,base⟩ := spred_exists_l I Z ⟨κ,kc⟩ ((ja_value_trans_l K ly) _ ac)
  obtain_dep ⟨e',R₀,dst⟩ := spred_exists_l I Z ⟨v,vt⟩
    ((real.trans_l Z) _ (main.1.bound_l sv).2)
  have pick : Dj_table_uniform_d k base κ U := tab.base base
  have rows : Dj_table_match_d k base dst κ δ U F :=
    fun {_ _} d₁ c₁ {_} x h hu η rep => real.pred_row_l Z ly base choice main sv dst d₁ c₁ x h hu η rep
  exact ⟨rows.level_l Z real main pick hw ob ly sv,
    e,L₀,base,e',R₀,dst,rows.elementary_l Z real main,rows.push_l Z real main pick⟩

end YesMetaZFC.SetTheory.InnerModel
