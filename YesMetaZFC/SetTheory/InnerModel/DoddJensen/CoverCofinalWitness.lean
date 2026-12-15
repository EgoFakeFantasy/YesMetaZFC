import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalSpan

/-! # K 中的复合见证在同一关系层内有界，不要求该层等于整个遗传窗口 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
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


theoremₛ dj_cofinal_span_l {P Q} {t : Core.Domain}
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (ly : Ja_value_d S t.val Y) (af : M.mem A F)
    (cp : Dj_core_d k ω P) (cq : Dj_core_d k ω Q) :
    ∃ T, M.mem T Y ∧ ∀ x, M.mem x A → ∀ y, M.mem y A →
      (∃ z, M.mem z Y ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q) →
        ∃ z, M.mem z T ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q := by
  let W := dj_core_zfc_l C hw
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J Wr reg.isCardinal
  have ah : M.mem A H.val := (dj_region_l Z hw hh A).mpr ((part A).mp af)
  let a : Core.Domain := ⟨A,H.property.transitive_l Z ah⟩
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) (⟨S,cs⟩ : Core.Domain) t
  have image : Ja_value_d S t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    Subtype.val im.inj im.full (A := ⟨S,cs⟩) (a := t) (Y := L) ll
  have eq := ja_value_unique_l K ly image
  subst Y
  obtainₛ B, sq := ⟪a × a⟫ using J via Wr
  have bh := ZFC.h_product_l W (dj_core_omega_l Z hw) reg wt hh (A := a) (B := a) ah ah sq
  obtain_dep ⟨μ,mt,sm⟩ := ZF.hmem_size_l J Wr ((hh B).mp bh)
  have hi : Ra_high_d l μ (⟨S,cs⟩ : Core.Domain) t L :=
    ⟨reg.isLimitOrdinal,Fc_high_d.of_bound_l J reg.isLimitOrdinal
      (fun _ sub => ZF.small_subset_bounded_l J Wr reg sub mt),ll⟩
  have entry (x y R : Core.Domain) : Rd_entry_d x y R ↔ Rd_entry_d x.val y.val R.val :=
    image_entry_iff_l (M := Core) (N := M) (Subtype.val : Core.Domain → M.Domain)
      im.inj im.full (KP.exists_pair l) Z.1 x y R
  obtain_dep ⟨T,ty,run⟩ := hi.span_pair_l W (reg.isCardinal.1.mem mt) sq sm
    (P := ⟨P,cp⟩) (Q := ⟨Q,cq⟩)
  refine ⟨T.val,ty,?_⟩
  rintro x xa y ya ⟨z,zl,xz,zy⟩
  let i : Core.Domain := ⟨x,a.property.transitive_l Z xa⟩
  let r : Core.Domain := ⟨y,a.property.transitive_l Z ya⟩
  let n : Core.Domain := ⟨z,L.property.transitive_l Z zl⟩
  obtain_dep ⟨w,wt',iw,wr⟩ := run i xa r ya
    ⟨n,zl,(entry i n _).mpr xz,(entry n r _).mpr zy⟩
  exact ⟨w.val,wt',(entry i w _).mp iw,(entry w r _).mp wr⟩

end YesMetaZFC.SetTheory.InnerModel
