import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanFinish

/-! # A single core relation on a bounded set cannot enumerate a cofinal trace -/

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


theoremₛ dj_span_trap_l {t : Core.Domain} (h : Dj_bounded_map_d X Y q)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q)
    (ay : M.mem A Y) (cp : Dj_core_d k ω P)
    (cover : ∀ x y, Rd_entry_d x y q → ∃ u, M.mem u A ∧ Rd_entry_d u y P ∧
      ∀ z, M.mem z Y → Rd_entry_d u z P → z = y) : False := by
  have yf := dj_cofinal_region_l C hw reg wt part cs rel ly
  have im := dj_core_inner_l Z ω
  have ot : M.IsOrdinal t.val :=
    (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := t)).mp reg.isCardinal.1
  have cy := cs.jensen_l Z hw ot ly
  obtain_dep ⟨B,sq⟩ := KP.kprod_exists_l k Y A
  have cb := cy.product_l Z hw (cy.transitive_l Z ay) sq
  obtain_dep ⟨T,ty,bound⟩ := dj_cofinal_span_l C hw reg wt part cs ly (yf _ ay) cp cb
  obtain_dep ⟨D,dy,td,tt⟩ := ja_transitive_enclosure_l Z ly ty
  obtain_dep ⟨x,y,xy,dy'⟩ := co D dy
  obtain_dep ⟨u,ua,uy,unique⟩ := cover x y xy
  have yy := (h.graph.bound_l xy).2
  obtain_dep ⟨w,tag⟩ := I.total y u
  have yu : Rd_entry_d y u B := ⟨w,tag,(sq w).mpr ⟨y,yy,u,ua,tag⟩⟩
  obtain_dep ⟨z,zt,uz,_⟩ := bound u ua u ua ⟨y,yy,uy,yu⟩
  have yd : M.mem y D := td T tt y (unique z (h.target T ty z zt) uz ▸ zt)
  exact KP.mem_irrefl_d k D (td y yd D dy')

end YesMetaZFC.SetTheory.InnerModel
