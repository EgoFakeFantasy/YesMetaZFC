import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFirstLift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeSupport

/-! # 主码下降的一次真实生成和参数固定

有真投影时先压低壳再选最小生成参数。若投影是整层序数高度，
直接使用基础关系作参数及原有的规范名，不以缺码落在层内为前提。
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


theoremₛ dj_window_height_gen_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (ay : M.mem A Y)
    (ht : Ra_height_d θ Y) (lim : M.IsLimitOrdinal θ) :
    Ra_r1_gen_d k ω d Y θ A := by
  have ty := ja_value_trans_l K ly
  refine dj_window_finite_program_l Z hw sy ty lim (fun x xt => ((ht x).mp xt).1)
    ay dj_native_read_sigma_l dj_native_read_closed_l ?_
  intro x xy
  obtain_dep ⟨t,tb,fin,ord,T,tB,W,wB,code⟩ := ra_si_name_cover_l Z hw oa ly xy
  refine ⟨t,tb,fin,fun z zt => (ht z).mpr ⟨ty t tb z zt,ord z zt⟩,?_⟩
  intro ξ e d
  rw [dj_native_read_sat_l Z sy ty ξ,e,d]
  exact ⟨fun ⟨_,_,_,_,name⟩ => ra_si_name_unique_l Z hw name code,
    fun eq => ⟨T,tB,W,wB,eq.symm ▸ code⟩⟩

theoremₛ Dj_window_solid_d.window_selector_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y) (ay : M.mem A Y)
    (low : M.MemberSubset θ Y) (pr : Ra_pr1_d k ω d Y θ) (rel : M.IsSetRelationOn I A θ)
    (solid : Dj_window_solid_d k ω A Y V) :
    ∃ p, M.mem p Y ∧ Ra_r1_gen_d k ω d Y θ p ∧
      (¬ M.mem θ Y → p = A) ∧
      ∀ {j b}, Spred_s1map_d I d S d S j sy.1 sy.1 → Rd_entry_d A A j →
        Rd_entry_d b p j → Ra_r1_gen_d k ω d Y θ b → b = p := by
  classical
  have ty := ja_value_trans_l K ly
  by_cases th : M.mem θ Y
  · obtain_dep ⟨q,w,qy,tag,gen⟩ := solid.window_generate_l Z hw oa ly sy amen ay th pr rel
    obtain_dep ⟨p,v,py,_,names,fix⟩ := dj_window_marked_l Z oa ly qy tag gen
    obtain_dep ⟨c,R,sx⟩ := spred_exists_l I Z ⟨A,ay⟩ (ty A ay)
    refine ⟨p,py,names,fun no => (no th).elim,?_⟩
    intro m b f aa bp gn
    have base := f.window_static_l Z sy sy ty ty aa sx sx
    exact (fix sx (base.s0_l I) aa bp gn).1
  have ht : Ra_height_d θ Y := by
    intro x
    refine ⟨fun xt => ⟨low x xt,pr.1.mem xt⟩,fun ⟨xy,ox⟩ => ?_⟩
    rcases KP.ordinal_trichotomy_l k ox pr.1 with eq | lt | lt
    · exact (th (eq ▸ xy)).elim
    · exact lt
    · exact (th (ty x xy θ lt)).elim
  have gen := dj_window_height_gen_l Z hw oa ly sy ay ht (ja_pr1_limit_l Z hw oa ly low pr)
  exact ⟨A,ay,gen,fun _ => rfl,fun {_ b} f aa ba _ => f.inject.2 b A A ba aa⟩

end YesMetaZFC.SetTheory.InnerModel
