import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowMinimum

/-! # 一张图的两套有界初等性已经足够传递规范选值

原基语言传递微段，主码语言传递实际截面。两者的底图严格相同。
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


theoremₛ Spred_s0map_d.window_order_segment_l {b T' D'}
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tt : Rd_entry_d T T' j) (dd : Rd_entry_d D D' j)
    (og : M.IsOrdinal γ) (seg : Ra_order_value_d A γ T D) :
    ∃ r, M.IsOrdinal r ∧ Ra_order_value_d B r T' D' := by
  have tx := f.inject.1.input_mem_of_pairMember tt
  have dx := f.inject.1.input_mem_of_pairMember dd
  have ty := f.inject.1.output_mem_of_pairMember tt
  have dy := f.inject.1.output_mem_of_pairMember dd
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨T,tx⟩ (fun _ => ⟨D,dx⟩),fun _ => ⟨T,tx⟩⟩
  let ξ : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨T',ty⟩ (fun _ => ⟨D',dy⟩),fun _ => ⟨T',ty⟩⟩
  have sat := (pr_order_seg_read_l Z oa lx sx (fun _ _ => Iff.rfl) ρ).mpr ⟨γ,og,seg⟩
  have out := f.sigma1_forward_l I pr_order_seg_sigma1_l pr_order_seg_closed_l
    ρ ξ (Fin.cases tt (fun _ => dd)) sat
  exact (pr_order_seg_read_l Z ob ly sy (fun _ _ => Iff.rfl) ξ).mp out

theoremₛ Spred_s0map_d.window_choice_l {b l N e W x u' a' i' s' x'}
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (op : M.IsOrdinal β) (ol : Ra_order_value_d A β X L)
    (oq : M.IsOrdinal γ) (oq' : Ra_order_value_d B γ Y Q)
    (src : Spred_d I l X A N) (dst : Spred_d I e Y B W)
    (base : Spred_s0map_d I l N e W j src.1 dst.1)
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1) (amen : Ra_closed_d U X)
    (uu : Rd_entry_d u u' j) (aa : Rd_entry_d a a' j) (ii : Rd_entry_d i i' j)
    (ss : Rd_entry_d s s' j) (xx : Rd_entry_d x x' j)
    (val : Ra_sw_val_d k U X L u a i s x) :
    Ra_sw_val_d k V Y Q u' a' i' s' x' := by
  obtain_dep ⟨T,D,E,⟨r,orr,seg⟩,cut,test⟩ :=
    (dj_amen_segment_l Z oa lx op ol amen).mp val
  obtain_dep ⟨T',ty,tt⟩ := f.inject.1.2.2 T.val T.property
  obtain_dep ⟨D',_,dd⟩ := f.inject.1.2.2 D.val D.property
  obtain_dep ⟨E',_,ee⟩ := f.inject.1.2.2 E.val E.property
  have tr := ja_value_trans_l K lx
  have tr' := ja_value_trans_l K ly
  obtain_dep ⟨r',or',seg'⟩ := base.window_order_segment_l Z oa lx ob ly src dst tt dd orr seg
  have cut' := (f.cut_l I k sx sy tr tr' tt ee).mp cut
  have test' := (f.window_minimum_l Z sx sy tr tr' ee tt dd uu aa ii ss xx).mp test
  exact dj_window_minimum_l Z oq oq' or' seg' ty cut' test'

end YesMetaZFC.SetTheory.InnerModel
