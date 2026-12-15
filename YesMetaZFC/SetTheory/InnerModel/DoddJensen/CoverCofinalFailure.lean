import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalRecover

/-! # 相同层上 κ 及 κ² 的漏码无法由同步代数覆盖 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Rj_algebra_d.span_failure_l
    (alg : Rj_algebra_d κ X (Dj_span_sync_d k ω q))
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (fn : Fn0_d X Y q) (sub : M.MemberSubset R X)
    (test : Rj_rel_d X (Dj_span_sync_d k ω q) (fun x _ => M.mem x R))
    (code : Rj_coded_d X (Dj_span_sync_d k ω q) H)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  obtain_dep ⟨i,ie,u,ut,small,miss⟩ := gap.new
  have ix := ja_value_ordinals_l K oe lx i ie
  obtain_dep ⟨D,cd,ud⟩ := alg.span_successor_l Z hw sub test code gap.step ut
  apply miss
  rcases small with ui|us
  · exact alg.span_recover_l Z oe lx fn cd ud ix ui
  · obtain_dep ⟨B,bx,sq⟩ := ja_prod_l k (ja_value_closed_l K oe lx).1 ix ix
    exact alg.span_recover_l Z oe lx fn cd ud bx (fun p pu => (sq p).mpr (us p pu))

theoremₛ Rj_algebra_d.span_parameter_l
    (alg : Rj_algebra_d κ X (Dj_span_sync_d k ω q))
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (fn : Fn0_d X Y q) (rx : M.mem R X)
    (code : Rj_coded_d X (Dj_span_sync_d k ω q) H)
    (gap : Ra_first_gap_d R η X a H T) : False :=
  alg.span_failure_l Z hw oe lx fn (alg.trans _ rx)
    (alg.bounded rx (φ := .mem (.bound 1) (.bound 2)) (.mem ..) ⟨rfl,rfl⟩
      (fun d x _ => M.mem x d) (fun _ => Formula.satisfies_mem_iff ..)) code gap

end YesMetaZFC.SetTheory.InnerModel
