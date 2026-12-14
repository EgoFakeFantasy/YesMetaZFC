import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRecode

/-! # 可附加到任意模型内归约状态的标记

无需在外层量化任意长度的公式链或预给整个拉回塔。基底可获得该标记；
每一次经过验证的真实主码归约将之传到下一层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Dj_window_locked_d / dj_window_locked_m (ω A Y V) in M using k, (kp_pair_l k) :=
  ⟪∃ d S p, Spred_d(d,Y,V,S) ∧ Dj_window_seal_d(ω,A,Y,V,d,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ dj_window_locked_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (ay : M.mem A Y) : Dj_window_locked_d k ω A Y A := by
  obtain_dep ⟨d,S,sy⟩ := spred_exists_l I Z ⟨A,ay⟩
    (ja_value_trans_l (ZF.models_kpi_l Z) ly A ay)
  exact ⟨d,S,A,sy,dj_window_initial_l Z hw oa ly sy ay⟩

theoremₛ Dj_window_locked_d.open_l
    (sy : Spred_d I d Y V S) (lock : Dj_window_locked_d k ω A Y V) :
    ∃ p, Dj_window_seal_d k ω A Y V d p := by
  obtain_dep ⟨d',S',p,sy',stamp⟩ := lock
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy sy'
  exact ⟨p,stamp⟩

theoremₛ Dj_window_locked_d.descend_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (hi : Spred_d I l H P C) (amen : Ra_closed_d P H)
    (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    (pr : Ra_pr1_d k ω l H θ) (wt : M.mem ω θ)
    (ph : M.mem p H) (gen : Ra_r1_gen_d k ω l H θ p)
    (h : Ra_r1_d k ω A β l H θ p α Y V d S)
    (ay : M.mem A Y) (lock : Dj_window_locked_d k ω A H P) :
    Dj_window_locked_d k ω A Y V := by
  obtain_dep ⟨t,old⟩ := lock.open_l Z hi
  obtain_dep ⟨z,stamp⟩ := h.window_recode_l Z hw ob lh hi amen ca cp pr wt ph gen ay old
  exact ⟨d,S,z,h.model,stamp⟩

end YesMetaZFC.SetTheory.InnerModel
