import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLowName

/-! # 不要求谓词成元的真低名

在单个鼠的原语言中回放同一生成程序。测度仅为谓词迹，生成参数不作更换，
第一步可用于任一低壳，第二步将原来的序数基扩大至给定极限。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ra_sw_hull_d.origin_names_l {σ x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (la : Ja_value_d R α H)
    (ob : M.IsOrdinal β) (lb : Ja_value_d R β B)
    (ht : Ra_height_d σ B) (lim : M.IsLimitOrdinal σ) (sub : M.MemberSubset B H)
    (src : Spred_d I c H R S) (og : M.IsOrdinal γ) (order : Ra_order_value_d R γ H L)
    (seed : ∀ y, M.mem y T ↔ M.mem y σ ∨ y = p)
    (hull : Ra_sw_hull_d k ω R H L T X) (xh : M.mem x X) :
    ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t σ ∧
      ∀ ξ : Env (smdl_structure_l I (R := S) src.1.2.1) 3,
        (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = x) := by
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

theoremₛ Ra_generated_d.origin_names_l {σ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (la : Ja_value_d R α H)
    (ob : M.IsOrdinal β) (lb : Ja_value_d R β B)
    (ht : Ra_height_d σ B) (lim : M.IsLimitOrdinal σ) (sub : M.MemberSubset B H)
    (src : Spred_d I c H R S) (bound : M.MemberSubset s σ)
    (ph : M.mem p H) (gen : Ra_generated_d k ω R H s p) :
    ∀ x, M.mem x H → ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t σ ∧
      ∀ ξ : Env (smdl_structure_l I (R := S) src.1.2.1) 3,
        (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = x) := by
  obtain_dep ⟨A,γ,L,T,cut,og,order,seed,old⟩ := gen
  have eq := Z.1.eq_of_same_members A R fun x =>
    ((ra_cut_iff_l.mp cut) x).trans ⟨And.right,fun xr => ⟨src.2.1 x xr,xr⟩⟩
  subst A
  obtainₛ U, read := ⟪σ ∪ {p}⟫
  have uh : M.MemberSubset U H := fun x xu =>
    ((read x).mp xu).elim (fun xs => sub x ((ht x).mp xs).1) (fun e => e.symm ▸ ph)
  obtain_dep ⟨W,h⟩ := dj_window_kernel_l Z ω R L uh
  have small : M.MemberSubset T W := fun x xt => h.1 x ((read x).mpr
    (((seed x).mp xt).imp (bound x) id))
  intro x xh
  exact h.origin_names_l Z hw oa la ob lb ht lim sub src og order read
    (old.2.2 W small h.2.1 x xh)


end YesMetaZFC.SetTheory.InnerModel
