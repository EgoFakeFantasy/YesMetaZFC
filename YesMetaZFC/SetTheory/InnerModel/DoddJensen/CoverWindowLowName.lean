import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowNameRead
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowNameSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer

/-! # 任意极限截面的低名

沿用原生程序回放，不假设给定高度是第一投影，也不把真有限支持
替换成外部的自然数。所有名字共用同一有序对参数。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_generated_d.window_low_name_l {σ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (la : Ja_value_d R α H)
    (ob : M.IsOrdinal β) (lb : Ja_value_d R β B)
    (ht : Ra_height_d σ B) (lim : M.IsLimitOrdinal σ) (sub : M.MemberSubset B H)
    (bound : ∀ i, M.mem i s → M.mem i σ ∨ i = σ)
    (rb : M.mem R H) (ph : M.mem p H) (src : Spred_d I c H R S)
    (sh : M.mem σ H) (gen : Ra_generated_d k ω R H s p) :
    ∃ q, M.mem q H ∧ KPair_d M q σ p ∧ ∀ x, M.mem x H →
      ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t σ ∧
        ∀ ξ : Env (smdl_structure_l I (R := S) src.1.2.1) 3,
          (ξ.bound 1).val = t → (ξ.bound 2).val = q →
          (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = x) := by
  obtain_dep ⟨q,γ,L,T,qh,tag,og,order,seed,hull⟩ :=
    gen.window_support_l Z hw oa la src sh bound rb ph
  refine ⟨q,qh,tag,?_⟩
  intro x xh
  have low := ra_limit_omega_l Z hw lim
  have nat y (yw : M.mem y ω) := ((ht y).mp (low y yw)).1
  obtain_dep ⟨n,F,E,i,V,nw,fB,eB,fn,er,fv,ix,rows⟩ :=
    hull.program_l Z hw og order ob lb ht low seed xh
  have iw := hw.transitive k n nw i (fv.input_mem_of_pairMember ix)
  let v : Fin 4 → {y // M.mem y B} := fun j => [⟨n,nat n nw⟩,⟨F,fB⟩,⟨E,eB⟩,⟨i,nat i iw⟩].get j
  obtain_dep ⟨z,data⟩ := rt_tuple_exists_l k (fun j => (v j).val)
  have zB := rd_tuple_mem_l k (ja_value_closed_l K ob lb).1 data (fun j => (v j).property)
  obtain_dep ⟨t,tB,fin,ord,U,uB,W,wB,code⟩ := ra_si_name_cover_l Z hw ob lb zB
  refine ⟨t,tB,fin,fun y hy => (ht y).mpr ⟨ja_value_trans_l K lb t tB y hy,ord y hy⟩,?_⟩
  intro ξ eq pe
  let w (j : Fin 4) : {y // M.mem y H} := ⟨(v j).val,sub _ (v j).property⟩
  have nam := dj_window_name_read_l Z hw oa la src ξ w (sub U uB) (sub W wB)
    (eq.symm ▸ code) data
  have replay := pr_sp_replay_read_l Z hw oa la og order src (fun _ _ => Iff.rfl)
    (fun y hy => sub y (nat y hy)) (dj_window_name_env ξ w) nw fn er
    (fv.mono_target_l I hull.2.1.1) (fun l y u ly lu => pe.symm ▸ rows l y u ly lu)
  exact nam.trans (replay.trans ⟨fun iy => fv.1.2 i _ _ iy ix, fun he => he.symm ▸ ix⟩)


end YesMetaZFC.SetTheory.InnerModel
