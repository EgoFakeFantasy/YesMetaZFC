import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeClip

/-! # 把附加谓词的可读性写成内部归纳条件

量化的是原层及更低层的内部程序、名表、真实坍塌和主码。既不引用
外部公式列表，也不对内部程序长度额外施加标准性。直接库存与通过
读名获得的库存分开列出，因为恒等图未必能解释负查询。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable (k : M.Models KP)

set_predicate Dj_color_source_d / dj_color_source_m (ω κ A L c X P) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪(∃ α, KP.ord0_sat_l(α) ∧ Ja_value_d(A,α,X)) ∧
    (∃ E, Spred_d(c,X,P,E)) ∧ (∀ x ∈ X, ∀ y, Ra_cut_d(P,x,y) → y ∈ X) ∧
    Dj_core_d(ω,X) ∧ Dj_core_d(ω,P) ∧ A ∈ X ∧ (∀ x ∈ L, x ∈ X) ∧
    (∃ ρ, Ra_pr1_d(ω,c,X,ρ) ∧ κ ∈ ρ) ∧
    ∀ u ∈ X, (∀ i ∈ u, i ∈ κ) → u ∈ L⟫

set_predicate Dj_color_input_d / dj_color_input_m (ω κ A L d C Q U) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪(Dj_color_source_d(ω,κ,A,L,d,C,Q) ∧ Dj_sigma_pool_d(ω,κ,d,C,U)) ∨
    ∃ c X P D H G, Dj_color_source_d(ω,κ,A,L,c,X,P) ∧
      Dj_machine_d(ω,κ,c,X,d,C,D,H) ∧ Dj_sigma_pool_d(ω,κ,c,X,G) ∧
      Dj_named_pool_d(ω,κ,D,H,C,G,U)⟫

set_predicate Dj_color_guard_d / dj_color_guard_m (ω κ A L δ j d C Q) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪∀ U, Dj_color_input_d(ω,κ,A,L,d,C,Q,U) → ∀ T F, Dj_ext_raw_d(κ,δ,j,U,T,F) →
    ∃ S, Dj_core_d(ω,S) ∧ (∀ y ∈ S, y ∈ T) ∧ Dj_table_color_d(δ,j,U,F,Q,S)⟫

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

structure Dj_color_table_d (k : M.Models KP) (ω κ A L δ Y j : M.Domain)
    {d C Q R : M.Domain} (hs : Spred_d (kp_pair_l k) d C Q R) (U T F m : M.Domain) : Prop where
  real : Dj_real_d k κ L δ δ Y j C U T F
  choice : Dj_choice_d κ L U
  main : Dj_principal_d κ δ C U T F m
  core : ∀ h, M.mem h U → Dj_core_d k ω h
  id : ∃ g, M.mem g U ∧ ∀ i, M.mem i κ → Rd_entry_d i i g
  trc : Dj_table_trace_d k hs κ L U
  pick : Dj_table_uniform_d k hs κ U
  base : ∀ {a V} (src : Spred_d (kp_pair_l k) a C A V), Dj_table_uniform_d k src κ U

end YesMetaZFC.SetTheory.InnerModel
