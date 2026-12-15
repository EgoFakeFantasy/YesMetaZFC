import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanInterior

/-! # 小基的首次遗漏严格超出整座反射壳 -/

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

theoremₛ Lr_map_d.span_external_l
    (m : Lr_map_d k ω B j Φ) (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (et : Rd_entry_d η t.val j)
    (re : M.mem ζ η) (rs : Rd_entry_d R S j)
    (rel : M.IsSetRelationOn I R ζ) (cs : Dj_core_d k ω S)
    (lx : Ja_value_d R η X)
    (gap : Ra_first_gap_d R η X a H T) (ub : M.mem U B) (ou : M.IsOrdinal U) :
    M.mem U a := by
  have out : ¬ M.mem a B := by
    intro ab
    obtain_dep ⟨b,ob,succ⟩ := KP.ordinal_successor_l k gap.ordinal
    have cl := rt_rd_closed_l m.trans m.ne_l (KPi.models_iff_l.mp m.native).1 k
    have bb := rd_succ_closed_l k cl ab succ
    obtain_dep ⟨V,lv⟩ := ja_value_exists_l K R b
    obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal succ gap.level lv)
    obtain_dep ⟨r,rq,x,xv,low,fresh⟩ := gap.new
    exact fresh (Lr_map_d.span_interior_l C hw m read wt ct et re rs rel cs lx ob bb lv xv rq low)
  rcases KP.ordinal_trichotomy_l k ou gap.ordinal with eq | lt | gt
  · exact (out (eq ▸ ub)).elim
  · exact lt
  · exact (out (m.trans U ub a gt)).elim

theoremₛ Lr_map_d.span_part_l
    (m : Lr_map_d k ω B j Φ) (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (et : Rd_entry_d η t.val j)
    (re : M.mem ζ η) (rs : Rd_entry_d R S j)
    (rel : M.IsSetRelationOn I R ζ) (cs : Dj_core_d k ω S)
    (lx : Ja_value_d R η X)
    (ef : Rd_entry_d E F j) (part : Dj_region_d k ω t.val F)
    (ob : M.IsOrdinal b) (bb : M.mem b B) (lu : Ja_value_d R b U) (xu : M.mem x U) :
    M.mem x X ↔ M.mem x E := by
  obtain_dep ⟨y,xy,_,cut⟩ := Lr_map_d.span_cut_l C hw m read wt ct et re rs rel cs lx ob bb lu xu
  exact cut.trans ((part y).symm.trans (m.mem_l Z hw xy ef).symm)

end YesMetaZFC.SetTheory.InnerModel
