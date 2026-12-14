import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowAbsolute

/-! # 双语言规范壳在 K 内，大小在背景内计算

P 是任意已在核心模型内的谓词，目标上不要求它顺从。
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

variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_window_small_l {P}
    (inf : M.IsInfiniteCardinal I ω μ) (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (ct : Dj_core_d k ω T) (sub : M.MemberSubset T Y) (sm : M.CardinalLessOrEqual I T μ) :
    ∃ β L H, M.IsOrdinal β ∧ Ra_order_value_d A β Y L ∧ Dj_core_d k ω H ∧
      M.CardinalLessOrEqual I H μ ∧ Ra_sw_hull_d k ω P Y L T H := by
  obtain_dep ⟨β,L,ob,ord⟩ := ja_order_rep_l Z oa ly
  obtain_dep ⟨H,h⟩ := dj_window_kernel_l Z ω P L sub
  obtain_dep ⟨_,_,fn,fc,_⟩ := h.window_run_l Z hw ob ord
  obtain_dep ⟨G,eq⟩ := dj_window_reflect_l Z (dj_core_zf_l Z hw) (dj_core_inner_l Z ω)
    (a := ⟨A,ca⟩) (v := ⟨P,cp⟩) (p := ⟨T,ct⟩) (dj_core_omega_l Z hw) hw ob ord h
  have ch : Dj_core_d k ω H := eq ▸ G.property
  exact ⟨β,L,H,ob,ord,ch,ZFC.fc_hull_bound_l I C hw inf fn inf.2 sm fc,h⟩

end YesMetaZFC.SetTheory.InnerModel
