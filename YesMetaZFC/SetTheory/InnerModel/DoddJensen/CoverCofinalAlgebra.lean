import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalCompose

/-! # 共尾真子窗所需的内部关系代数 -/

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


theoremₛ Dj_bounded_map_d.span_algebra_l {t : Core.Domain}
    (h : Dj_bounded_map_d X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (ly : Ja_value_d S t.val Y) (yf : M.MemberSubset Y F)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ) :
    Rj_algebra_d κ X (Dj_span_sync_d k ω q) := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) (⟨S,cs⟩ : Core.Domain) t
  have image : Ja_value_d S t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    Subtype.val im.inj im.full (A := ⟨S,cs⟩) (a := t) (Y := L) ll
  have eq := ja_value_unique_l K ly image
  have cy : Dj_core_d k ω Y := eq.symm ▸ L.property
  refine ⟨h.source,?_,ix,ne,?_,?_,?_,?_,?_⟩
  · intro x y z xx yx tag
    have cl := (ja_value_closed_l K oe lx).1
    obtain_dep ⟨D,dx,pair⟩ := cl.exists_l k .pair xx yx xx
    obtain_dep ⟨U,ux,sq⟩ := ja_prod_l k cl dx dx
    exact h.source U ux z ((sq z).mpr ⟨x,(pair x).mpr (.inl rfl),y,(pair y).mpr (.inr rfl),tag⟩)
  · intro d dx φ dp cp P read
    exact h.span_formula_l C hw oe lx cy dx dp cp P read
  · intro P Q rp rq
    exact h.span_comp_l C hw oe lx reg wt part cs ly cy yf co rp rq
  · intro P Q rp rq
    exact h.span_inter_l C hw oe lx cy rp rq
  · intro P rp
    exact h.span_compl_l C hw oe lx cy rp
  · intro P rp
    exact h.span_flip_l C hw oe lx cy rp

end YesMetaZFC.SetTheory.InnerModel
