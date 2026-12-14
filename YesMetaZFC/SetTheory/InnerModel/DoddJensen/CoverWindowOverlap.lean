import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRecover
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHigh

/-! # 任一小关系层都覆盖大遗传窗口的相应部分

正则性仅在 K 内使用。关系层无需穷尽 H(τ)；用原来的同一个
K 内遗传小集合收集它所见的所有相对层元素。
-/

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

theoremₛ dj_window_bound_l {t : Core.Domain}
    (reg : Core.IsRegularCardinal J t) (part : Dj_region_d k ω t.val F)
    (cs : Dj_core_d k ω S) (ly : Ja_value_d S t.val Y)
    (u : M.Domain) (uf : M.mem u F) :
    ∃ v, M.mem v Y ∧ ∀ x, M.mem x u → M.mem x Y → M.mem x v := by
  let W := dj_core_zfc_l C hw
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J Wr reg.isCardinal
  have uh : M.mem u H.val := (dj_region_l Z hw hh u).mpr ((part u).mp uf)
  let U : Core.Domain := ⟨u,H.property.transitive_l Z uh⟩
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) (⟨S,cs⟩ : Core.Domain) t
  have image : Ja_value_d S t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    Subtype.val im.inj im.full (A := ⟨S,cs⟩) (a := t) (Y := L) ll
  have eq := ja_value_unique_l K ly image
  subst Y
  obtain_dep ⟨D,cut⟩ := ra_cut_exists_l l L U
  have small := ZF.h_subsets_l J Wr reg.isLimitOrdinal hh (B := U) uh D
    (fun x hx => (cut.1 x hx).1)
  obtain_dep ⟨μ,mt,sm⟩ := ZF.hmem_size_l J Wr ((hh D).mp small)
  have hi : Ra_high_d l μ (⟨S,cs⟩ : Core.Domain) t L :=
    ⟨reg.isLimitOrdinal,Fc_high_d.of_bound_l J reg.isLimitOrdinal
      (fun _ sub => ZF.small_subset_bounded_l J Wr reg sub mt),ll⟩
  obtain_dep ⟨b,V,bt,lv,dv⟩ := hi.bound_l W (reg.isLimitOrdinal.1.mem mt) sm
    (fun x hx => (cut.1 x hx).2)
  exact ⟨V.val,ja_value_mem_l (ZF.models_kpi_l Wr) bt lv ll,fun x xu xl =>
    dv ⟨x,U.property.transitive_l Z xu⟩ (cut.2 _ xu xl)⟩

end YesMetaZFC.SetTheory.InnerModel

/-! # 在同一张图上同时覆盖源与目标窗口的交部

由目标端收集界，取共尾像中的一个覆盖元；再取传递包络的像。
反向不要求原像上的窗口交集本身已在小域内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_bounded_map_d.window_overlap_l {q u v}
    (h : Dj_bounded_map_d E F j) (lx : Ja_value_d R η X)
    (sub : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (fn : Fn0_d X Y q) (co : Ra_cofinal_d Y q)
    (bound : ∀ u, M.mem u F → ∃ v, M.mem v Y ∧ ∀ x, M.mem x u → M.mem x Y → M.mem x v)
    (uv : Rd_entry_d u v j) :
    ∃ a b, Rd_entry_d a b q ∧
      (∀ x, M.mem x u → M.mem x X → M.mem x a) ∧
      (∀ y, M.mem y v → M.mem y Y → M.mem y b) := by
  obtain_dep ⟨D,dy,all⟩ := bound v (h.graph.bound_l uv).2
  obtain_dep ⟨i,w,iw,dw⟩ := co D dy
  obtain_dep ⟨a,ax,ta,ia⟩ := ja_transitive_enclosure_l Z lx (fn.bound_l iw).1
  obtain_dep ⟨b,_,ab⟩ := fn.2.1 a ax
  have edge := sub a b ab
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have move := h.delta (φ := Formula.isTransitive (.newest : Term 1))
    (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
    (ρ a) (ρ b) (fun _ => edge)
  have tb : M.TransitiveSet b := (Formula.satisfies_isTransitive_iff ..).mp
    (move.mp ((Formula.satisfies_isTransitive_iff ..).mpr ta))
  have db := tb w ((h.member_l (sub i w iw) edge).mp ia) D dw
  have cover y yv yy := tb D db y (all y yv yy)
  refine ⟨a,b,ab,?_,cover⟩
  intro x xu xx
  obtain_dep ⟨y,_,xy⟩ := fn.2.1 x xx
  have e := sub x y xy
  exact (h.member_l e edge).mpr (cover y ((h.member_l e uv).mp xu) (fn.bound_l xy).2)

end YesMetaZFC.SetTheory.InnerModel
