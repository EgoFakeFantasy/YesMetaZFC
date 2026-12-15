import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSolid

/-! # 严格低首投影的实质消去，不依赖投影恰等于基关系的界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ζ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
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
variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include hw



theoremₛ Dj_bounded_map_d.span_marker_l {t : Core.Domain}
    (h : Dj_bounded_map_d X Y q) (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (f : Spred_s1map_d I c V d W j src.1 dst.1)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (proj : Ra_pr1_d k ω c H θ) (te : M.mem θ η) : False := by
  obtain ⟨φ,hp,cp,p,B,ph,bx,names⟩ :=
    solid.span_names_l Z src hw le lx oa lh ea ze pred amen proj te
  exact h.span_short_l C hw src dst reg wt part cs rel ly co m cl cq ct same f hp cp ph bx names

end YesMetaZFC.SetTheory.InnerModel
