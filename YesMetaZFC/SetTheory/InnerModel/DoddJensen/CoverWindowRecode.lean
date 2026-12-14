import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowDelegate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBack
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrbit

/-! # 基层与归约步的同一个内部恢复不变量 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z




theoremₛ dj_window_initial_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y A S) (ay : M.mem A Y) :
    Dj_window_seal_d k ω A Y A d A := by
  apply dj_window_receipt_l Z (fun _ B U => Ja_member_d B U) hw oa ly sy ay
  intro γ' X' B' c' U' R' j' og lx sx f _ ba
  have ua := (f.s0_l I).window_base_l Z sx sy (ja_value_trans_l K lx) ba
  exact ⟨γ',X',og,lx,f.inject.1.input_mem_of_pairMember ua⟩

theoremₛ Ra_r1_d.window_recode_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (hi : Spred_d I l H P C) (amen : Ra_closed_d P H)
    (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    (pr : Ra_pr1_d k ω l H θ) (wt : M.mem ω θ)
    (ph : M.mem p H) (gen : Ra_r1_gen_d k ω l H θ p)
    (h : Ra_r1_d k ω A β l H θ p α Y V d S)
    (ay : M.mem A Y) (old : Dj_window_seal_d k ω A H P l t) :
    ∃ z, Dj_window_seal_d k ω A Y V d z := by
  have low : M.MemberSubset θ H := fun x xt => h.initial _ ((h.height x).mp xt).1
  have lim := ja_pr1_limit_l Z hw ob lh low pr
  obtain_dep ⟨φ,hp,hc,names⟩ := h.window_names_l Z hw ob lh hi amen lim gen
  obtain_dep ⟨D,G,machine,good⟩ :=
    h.presentation_l Z hw ob lh pr hi ph wt amen ca cp hp hc names
  have native := h.native_graph_l Z hw ob lh pr hi ph wt ay hp hc machine good
  obtain_dep ⟨z,zy,move⟩ := machine.window_delegate_l Z h.index.1 h.level hw ob lh amen
    native old.1 ph h
  refine ⟨z,dj_window_receipt_l Z (fun _ B U => Ja_member_d B U) hw h.index.1 h.level h.model zy ?_⟩
  intro γ' X' B' c' U' R' j' og lx sx f pr' ba
  obtain_dep ⟨δ',F',Q',b,L',g',_,lf,_,same,tr,_,_,_,_,pull,sm,m⟩ := move og lx sx f pr' ba
  exact pull (dj_window_recover_l Z (fun _ B U => Ja_member_d B U) hw ob lh hi amen old sm m (ja_value_trans_l K lf) tr (same _ _ ba))

end YesMetaZFC.SetTheory.InnerModel
