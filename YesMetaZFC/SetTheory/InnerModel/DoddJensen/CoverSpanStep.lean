import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanTrace

/-! # 对首缺后继的微步图作模型内部归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Rj_algebra_d.flame_successor_l (hw : M.IsOmega ω)
    (alg : Rj_algebra_d κ X (Dj_flame_d k ω X Γ c)) (sub : M.MemberSubset R X)
    (test : Rj_rel_d X (Dj_flame_d k ω X Γ c) (fun x _ => M.mem x R))
    (code : Rj_coded_d X (Dj_flame_d k ω X Γ c) H)
    (step : Ja_step_d R H T) (ut : M.mem U T) :
    ∃ D, Rj_coded_d X (Dj_flame_d k ω X Γ c) D ∧ M.mem U D := by
  obtain_dep ⟨_,F,fn,start,next,tr,_,cover⟩ := ja_step_finite_l Z hw code.1 step
  obtainₛ W, read := ⟪i ∈ ω | ∀ B, rd_entry0_sat_l(i,B,F) → ∃ D,
    (Formula.satisfies_isTransitive_iff(D) ∧ X ⊆ D ∧ ∃ P Q,
      Dj_flame_d(ω,X,Γ,c,P) ∧ Dj_flame_d(ω,X,Γ,c,Q) ∧ Rj_table_d(X,D,P,Q)) ∧ B ∈ D⟫
  have all := hw.induction (fun i => ∀ S, Rd_entry_d i S F →
      ∃ D, Rj_coded_d X (Dj_flame_d k ω X Γ c) D ∧ M.mem S D) ⟨W,read⟩ (by
    intro o zero S os
    have eq := fn.1.2 o H S (start o zero) os
    exact eq ▸ code.self_l Z alg) (by
    intro i iw ih l li S ls
    obtain_dep ⟨A,_,ia⟩ := fn.2.2 i iw
    obtain_dep ⟨D,cd,ad⟩ := ih A ia
    exact Rj_coded_d.micro_l Z alg cd (fun h => alg.span_trace_l sub test h)
      ad (tr i A ia).2 (next i l A S li ia ls))
  obtain_dep ⟨i,S,is',us⟩ := (cover U).mp ut
  obtain_dep ⟨D,cd,sd⟩ := all i (fn.input_mem_of_pairMember is') S is'
  exact ⟨D,cd,cd.1 S sd U us⟩

end YesMetaZFC.SetTheory.InnerModel
