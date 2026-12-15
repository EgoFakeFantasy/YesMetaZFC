import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverOriginCodes
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity

/-! # 从实际迭代保留一套共同读名参数

使用原始历史的首尾箭头，支持号界取输入极限和真实临界点的较小者。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_leg_d.origin_codes_l {σ}
    (hw : M.IsOmega ω) (leg : Dj_leg_d k κ X U δ Y V j) (ux : M.MemberSubset U X)
    (gen : Dj_gen1_d k ω κ X U s p) (lim : M.IsLimitOrdinal σ) (cap : M.MemberSubset s σ) :
    ∃ c R d S, ∃ sx : Spred_d I c X U R, ∃ sy : Spred_d I d Y V S, ∃ q,
      Spred_s1map_d I c R d S j sx.1 sy.1 ∧ Rd_entry_d κ δ j ∧ Rd_entry_d p q j ∧
      ∀ x y, Rd_entry_d x y j → ∃ t, Finite_d I ω t ∧ M.MemberSubset t σ ∧
        M.mem t X ∧ M.mem t Y ∧ ∀ ξ : Env (smdl_structure_l I (R := S) sy.1.2.1) 3,
          (ξ.bound 1).val = t → (ξ.bound 2).val = q →
          (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = y) := by
  obtain_dep ⟨_,_,_,_,_,_,o,i,c,R,d,S,hist,_,so,si,map⟩ := leg
  have h := (dj_history0_iff_l k).mp hist
  have src := h.trace_model_l Z ux so
  have dst := h.trace_model_l Z ux si
  have st := (h.stages o κ X U c R so).1
  have en := (h.stages i δ Y V d S si).1
  have g := (h.elementary_l Z).arrows o i j c X U R d Y V S map so.2.2.1 si.2.2.1 src.2 dst.2
  obtain_dep ⟨q,_,pq⟩ := g.inject.1.2.2 p gen.parameter_mem_l
  refine ⟨c,R,d,S,src.2,dst.2,q,g,h.critical o i j κ δ map so.1 si.1,pq,?_⟩
  intro x y xy
  rcases KP.ordinal_trichotomy_l k lim.1 st.ordinal with eq | lt | gt
  · exact gen.origin_codes_l Z hw src.2 dst.2 st en g pq lim cap
      (fun z hz => h.fixed_l Z map so.1 (eq ▸ hz)) xy
  · exact gen.origin_codes_l Z hw src.2 dst.2 st en g pq lim cap
      (fun z hz => h.fixed_l Z map so.1 (st.ordinal.transitive σ lt z hz)) xy
  · obtain_dep ⟨t,fin,sub,tx,ty,read⟩ := gen.origin_codes_l Z hw src.2 dst.2 st en g pq
      st.limit_l (st.ordinal.transitive s gen.1) (fun z hz => h.fixed_l Z map so.1 hz) xy
    exact ⟨t,fin,fun z hz => lim.1.transitive κ gt z (sub z hz),tx,ty,read⟩


end YesMetaZFC.SetTheory.InnerModel
