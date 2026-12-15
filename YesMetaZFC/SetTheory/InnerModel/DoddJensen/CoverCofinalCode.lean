import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalRegion
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationMicro

/-! # 从已编码的真前驱取其整个内部微步极限，而非仅从标签层自身起步 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


omit Z in
theoremₛ Rj_algebra_d.span_trace_l {G : M.Domain → Prop}
    (alg : Rj_algebra_d κ X G)
    (sub : M.MemberSubset R X)
    (test : Rj_rel_d X G (fun x _ => M.mem x R))
    (h : Rj_chart_m X G D) :
    Rj_rel_d X G (fun x _ => M.mem (h.π x) R) := by
  apply (h.old.comp_l alg test).congr_l
  intro x _ _ _
  constructor
  · rintro ⟨y,_,eq,yr⟩
    exact eq.symm ▸ yr
  · intro e
    exact ⟨h.π x,sub _ e,rfl,e⟩

theoremₛ Rj_algebra_d.span_successor_l (hw : M.IsOmega ω)
    (alg : Rj_algebra_d κ X (Dj_span_sync_d k ω q)) (sub : M.MemberSubset R X)
    (test : Rj_rel_d X (Dj_span_sync_d k ω q) (fun x _ => M.mem x R))
    (code : Rj_coded_d X (Dj_span_sync_d k ω q) H)
    (step : Ja_step_d R H T) (ut : M.mem U T) :
    ∃ D, Rj_coded_d X (Dj_span_sync_d k ω q) D ∧ M.mem U D := by
  obtain_dep ⟨_,F,fn,start,next,tr,_,cover⟩ := ja_step_finite_l Z hw code.1 step
  obtainₛ W, read := ⟪i ∈ ω | ∀ B, rd_entry0_sat_l(i,B,F) → ∃ D,
    (Formula.satisfies_isTransitive_iff(D) ∧ X ⊆ D ∧ ∃ P Q,
      Dj_span_sync_d(ω,q,P) ∧ Dj_span_sync_d(ω,q,Q) ∧ Rj_table_d(X,D,P,Q)) ∧ B ∈ D⟫
  have all := hw.induction (fun i => ∀ S, Rd_entry_d i S F →
      ∃ D, Rj_coded_d X (Dj_span_sync_d k ω q) D ∧ M.mem S D) ⟨W,read⟩ (by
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
