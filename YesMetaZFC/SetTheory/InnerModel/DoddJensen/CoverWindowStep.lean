import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSelector
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBadge

/-! # 真实第一投影的一次压缩：无须预给生成或主码

在 η 以上的严格工作段内，关系的整个方块均可进入较低层。
投影等于 η 的终端仍获得读名机，但不声称基础关系在终端是元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_base_mem_l
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (rel : M.IsSetRelationOn I A η) (ey : M.mem η Y) : M.mem A Y := by
  have cl := ja_value_closed_l K oa ly
  obtain_dep ⟨Q,qy,sq⟩ := ja_prod_l k cl.1 ey ey
  refine cl.2 Q qy A ⟨?_,fun _ _ h => h⟩
  intro x xa
  obtain_dep ⟨i,j,pair⟩ := rel.1 x xa
  obtain ⟨ie,je⟩ := rel.2 i j ⟨x,pair,xa⟩
  exact ⟨(sq x).mpr ⟨i,ie,j,je,pair⟩,xa⟩

theoremₛ Dj_window_solid_d.window_step_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y)
    (ca : Dj_core_d k ω A) (cv : Dj_core_d k ω V)
    (low : M.MemberSubset θ Y) (pr : Ra_pr1_d k ω d Y θ) (wt : M.mem ω θ)
    (rel : M.IsSetRelationOn I A η) (ey : M.mem η Y) (et : M.MemberSubset η θ)
    (lock : Dj_window_locked_d k ω A Y V) (solid : Dj_window_solid_d k ω A Y V) :
    ∃ p β X U c R, M.mem p Y ∧ Ra_r1_gen_d k ω d Y θ p ∧ (¬ M.mem θ Y → p = A) ∧
      ∃ h : Ra_r1_d k ω A α d Y θ p β X U c R,
        Dj_core_d k ω U ∧ (∃ D G, Dj_names_d k ω h.model sy D G) ∧
        (M.mem η θ → Ra_closed_d U X →
          (∀ t, M.mem t X → ∀ z, M.mem z Y → M.MemberSubset z t → M.mem z X) →
          M.mem A X ∧ Dj_window_locked_d k ω A X U ∧ Dj_window_solid_d k ω A X U) := by
  have ay := dj_window_base_mem_l Z oa ly rel ey
  have bound : M.IsSetRelationOn I A θ := by
    refine ⟨rel.1,?_⟩
    intro x y xy
    obtain ⟨xe,ye⟩ := rel.2 x y xy
    exact ⟨et x xe,et y ye⟩
  obtain_dep ⟨p,py,gen,high,fixed⟩ := solid.window_selector_l Z hw oa ly sy amen ay low pr bound
  obtain_dep ⟨U,code⟩ := ra_mc_exists_l Z (c := d) (C := Y) (ρ := θ) (p := p) hw
  obtain_dep ⟨β,X,c,R,h⟩ := ra_r1_exists_l Z hw oa ly low pr code
  have cu := code.amen_core_l Z hw oa ly (ca.jensen_l Z hw oa ly) cv sy amen pr.1 low py
  have lim := ja_pr1_limit_l Z hw oa ly low pr
  obtain_dep ⟨φ,hp,cp,names⟩ := h.window_names_l Z hw oa ly sy amen lim gen
  obtain_dep ⟨D,G,machine,_⟩ := h.presentation_l Z hw oa ly pr sy py wt amen ca cv hp cp names
  refine ⟨p,β,X,U,c,R,py,gen,high,h,cu,⟨D,G,machine⟩,?_⟩
  intro lt cl relative
  have ax := dj_window_base_mem_l Z h.index.1 h.level rel ((h.height η).mp lt).1
  exact ⟨ax,lock.descend_l Z hw oa ly sy amen ca cv pr wt py gen h ax,
    solid.descend_l Z hw oa ly sy amen ca cv pr wt py gen h ax cl relative @fixed⟩

end YesMetaZFC.SetTheory.InnerModel
