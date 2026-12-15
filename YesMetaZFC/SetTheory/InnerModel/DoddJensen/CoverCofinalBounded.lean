import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalGap

/-! # 小支撑的基关系自动由一次真实截面取回 -/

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


theoremₛ Dj_embedding_d.cofinal_bounded_l {ζ} {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (ze : M.mem ζ η) (src : M.IsSetRelationOn I R ζ)
    (code : Rj_coded_d X (Dj_span_sync_d k ω q) H)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have alg := h.cofinal_algebra_l C hw oe lx reg wt part cs rel ly co ix ne
  have zx := ja_value_ordinals_l K oe lx ζ ze
  have cl := ja_value_closed_l K oe lx
  obtain_dep ⟨D,dx,sq⟩ := ja_prod_l k cl.1 zx zx
  have cut : Ra_cut_d R D R := by
    refine ⟨?_,fun _ _ e => e⟩
    intro z zr
    obtain_dep ⟨x,y,tag⟩ := src.1 z zr
    obtain ⟨xz,yz⟩ := src.2 x y ⟨z,tag,zr⟩
    exact ⟨(sq z).mpr ⟨x,xz,y,yz,tag⟩,zr⟩
  exact alg.span_parameter_l Z hw oe lx (h.span_bounded_l Z hw).graph (cl.2 D dx R cut) code gap

end YesMetaZFC.SetTheory.InnerModel
