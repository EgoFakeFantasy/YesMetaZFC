import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalAlgebra
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPart

/-! # 从相对谓词的真支撑而非 H(τ) 等号给出完整小窗代数 -/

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


theoremₛ dj_cofinal_region_l {t : Core.Domain} (reg : Core.IsRegularCardinal J t)
    (wt : M.mem ω t.val) (part : Dj_region_d k ω t.val F)
    (cs : Dj_core_d k ω S) (rel : M.IsSetRelationOn I S t.val)
    (ly : Ja_value_d S t.val Y) : M.MemberSubset Y F := by
  have im := dj_core_inner_l Z ω
  let s : Core.Domain := ⟨S,cs⟩
  have rs : Core.IsSetRelationOn J s t := by
    constructor
    · intro p ps
      obtain_dep ⟨x,y,tag⟩ := rel.1 p.val ps
      obtain_dep ⟨u,v,h,_,_⟩ := image_kpair_pull_l l Z.1 Subtype.val im.inj im.full (p := p) tag
      exact ⟨u,v,h⟩
    · intro x y xy
      obtain_dep ⟨p,tag,ps⟩ := xy
      exact rel.2 x.val y.val ⟨p.val,
        Model.Forcing.Internal.image_kpair_l (M := Core) (N := M) Subtype.val im.full tag,ps⟩
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) s t
  have image : Ja_value_d S t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    Subtype.val im.inj im.full (A := s) (a := t) (Y := L) ll
  have eq := ja_value_unique_l K ly image
  subst Y
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J Wr reg.isCardinal
  have sub := dj_window_part_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw)
    reg.isLimitOrdinal wt hh rs ll
  intro x xl
  let u : Core.Domain := ⟨x,L.property.transitive_l Z xl⟩
  exact (part x).mpr ((dj_region_l Z hw hh x).mp (sub u xl))

theoremₛ Dj_embedding_d.cofinal_algebra_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ) :
    Rj_algebra_d κ X (Dj_span_sync_d k ω q) :=
  (h.span_bounded_l Z hw).span_algebra_l C hw oe lx reg wt part cs ly
    (dj_cofinal_region_l C hw reg wt part cs rel ly) co ix ne

end YesMetaZFC.SetTheory.InnerModel
