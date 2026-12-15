import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalTrace

/-! # 无全局小谓词假设的后继层反证 -/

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


theoremₛ Dj_embedding_d.cofinal_gap_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (src : M.IsSetRelationOn I R η)
    (cut : ∀ A B, Rd_entry_d A B q →
      ∃ U V, Rd_entry_d U V q ∧ Ra_cut_d R A U ∧ Ra_cut_d S B V)
    (code : Rj_coded_d X (Dj_span_sync_d k ω q) H)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have alg := h.cofinal_algebra_l C hw oe lx reg wt part cs rel ly co ix ne
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) (⟨S,cs⟩ : Core.Domain) t
  have image : Ja_value_d S t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    Subtype.val im.inj im.full (A := ⟨S,cs⟩) (a := t) (Y := L) ll
  have eq := ja_value_unique_l K ly image
  have cy : Dj_core_d k ω Y := eq.symm ▸ L.property
  have sub : M.MemberSubset R X := by
    intro z zr
    obtain_dep ⟨x,y,tag⟩ := src.1 z zr
    obtain ⟨xe,ye⟩ := src.2 x y ⟨z,tag,zr⟩
    exact alg.pair (ja_value_ordinals_l K oe lx x xe) (ja_value_ordinals_l K oe lx y ye) tag
  have m := h.span_bounded_l Z hw
  exact alg.span_failure_l Z hw oe lx m.graph sub (m.span_test_l C hw oe lx cy cs cut) code gap

end YesMetaZFC.SetTheory.InnerModel
