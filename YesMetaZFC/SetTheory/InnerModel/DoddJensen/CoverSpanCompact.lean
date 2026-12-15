import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanExternal

/-! # 壳内各级对任意原像小容器的完整回收 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw


variable {ζ x y r : M.Domain} {t : Core.Domain}

theoremₛ Lr_map_d.span_compact_l
    (m : Lr_map_d k ω B j Φ) (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (et : Rd_entry_d η t.val j)
    (re : M.mem ζ η) (rs : Rd_entry_d R S j)
    (rel : M.IsSetRelationOn I R ζ) (cs : Dj_core_d k ω S)
    (lx : Ja_value_d R η X)
    (da : Rd_entry_d D A j) (ah : Dj_hered_d k ω t.val A)
    (ob : M.IsOrdinal b) (bb : M.mem b B) (lu : Ja_value_d R b U) (xu : M.mem x U)
    (sub : M.MemberSubset x D) : M.mem x X := by
  obtain_dep ⟨y,xy,cy,cut⟩ := Lr_map_d.span_cut_l C hw m read wt ct et re rs rel cs lx ob bb lu xu
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have inside := (map.subset_l Z hw m.trans tr src dst xy da).mp sub
  obtain_dep ⟨G,hh⟩ := ZF.h_exists_l J Wr ct
  have ag := (dj_region_l Z hw hh A).mpr ah
  have wo := dj_core_omega_l Z hw
  have lim := ZF.infiniteCardinal_isLimitOrdinal Wr J wo (ZF.omega_cardinal_l J Wr wo)
    ⟨ct,ZF.exists_inclusionInjection Wr J (ct.1.transitive _ wt)⟩
  apply cut.mpr
  apply (dj_region_l Z hw hh y).mp
  exact ZF.h_subsets_l J Wr lim hh (B := ⟨A,G.property.transitive_l Z ag⟩) ag
    ⟨y,cy⟩ (fun i => inside i.val)

end YesMetaZFC.SetTheory.InnerModel
