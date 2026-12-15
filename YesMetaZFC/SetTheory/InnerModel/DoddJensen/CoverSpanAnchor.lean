import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanUp

/-! # 首投影等于窗高时，凝聚参数给足所有有效标签 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ Dj_window_solid_d.span_anchor_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (proj : Ra_pr1_d k ω c H η) :
    ∃ D, Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y := by
  have low : M.MemberSubset η H := fun i ie => ja_value_ordinals_l K oa lh _ (ea _ ie)
  have rh := dj_window_base_mem_l Z oa lh pred (low _ ze)
  have rp : M.IsSetRelationOn I R η := ⟨pred.1,fun x y xy =>
    ⟨le.1.transitive _ ze _ (pred.2 x y xy).1,le.1.transitive _ ze _ (pred.2 x y xy).2⟩⟩
  obtain_dep ⟨p,ph,names,_,_⟩ := solid.window_selector_l Z hw oa lh src amen rh low proj rp
  obtain_dep ⟨Q',master⟩ := ra_mc_exists_l Z (c := c) (C := H) (ρ := η) (p := p) hw
  obtain_dep ⟨β,B,c',S',red⟩ := ra_r1_exists_l Z hw oa lh low proj master
  have be : M.MemberSubset β η := fun x xb =>
    (red.height x).mpr ⟨ja_value_ordinals_l K red.index.1 red.level x xb,red.index.1.mem xb⟩
  obtain ⟨φ,ds,cs,read⟩ := red.window_names_l Z hw oa lh src amen le names
  refine Spred_d.span_cells_l Z src hw (ja_value_trans_l K lh)
    (ja_value_mono_l K ea lx lh) ph ds cs ?_
  intro y yh
  obtain_dep ⟨t,tb,_,_,lookup⟩ := read y yh
  exact ⟨t,ja_value_mono_l K be red.level lx t tb,lookup⟩

end YesMetaZFC.SetTheory.InnerModel
