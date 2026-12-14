import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandConditional
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveChoice

/-! # 由混合表的条件选择恢复有界选择

按 active_choice_l 的纯语言变换，替换实际见证来源；
不把外层的任意坐标真值集强行当成 H 的元素。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1

variable (real : Dj_real_d k κ L δ δ A j X G T F)


variable (part : Dj_band_select_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
include real part trc

theoremₛ Dj_real_d.band_choice_l (tx : M.TransitiveSet X) :
    Dj_choice_d κ L G := by
  have read {n} {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed)
      {h : Fin n → M.Domain} (hg : ∀ i, M.mem (h i) G)
      {i} (ik : M.mem i κ) {ρ : Env N n} (rv : ∀ r, Rd_entry_d i (ρ.bound r).val (h r)) :
      Formula.satisfies ρ (pr_base_m φ) ↔ Dj_point_d h φ i := by
    refine (pr_base_sat_l I k src tx _ _ hp).trans ?_
    have equ := dj_point_env_l (fun r => real.functions _ (hg r)) ik
      (fun r => (ρ.bound r).val) rv φ
    exact (Formula.closed_env_l φ cp (ρ := pr_env_l I (hs := src) ρ)
      (η := ⟨fun r => (ρ.bound r).val,fun _ => i⟩) rfl).trans equ.symm
  refine ⟨?_,?_⟩
  · intro n h hg φ hp cp
    obtain_dep ⟨J,jl,jk,ev⟩ := trc h hg (.bounded (.pure hp)) (pr_base_closed_l _ cp)
    refine ⟨J,jl,fun i => ?_⟩
    by_cases ik : M.mem i κ
    · obtain ⟨ρ,rv⟩ := real.env_l Z (src := src) h hg ik
      exact ((ev i ik ρ rv).trans (read hp cp hg ik rv)).trans (and_iff_right ik).symm
    · exact iff_of_false (fun h => ik (jk _ h)) (fun h => ik h.1)
  · intro n h hg t ht φ hp cp
    let ψ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
    have d : ψ.IsDelta0 := .conj (.mem ..) hp
    have c : ψ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,cp⟩
    obtain_dep ⟨g,gg,sel⟩ := part
      (.bounded (.pure d)) (pr_base_closed_l _ c) h hg
    refine ⟨g,gg,fun i ik hit => ?_⟩
    obtain ⟨ρ,rv⟩ := real.env_l Z (src := src) h hg ik
    have ok := (read (.existsMem t hp) ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,cp⟩)
      hg ik rv).mpr hit
    obtain_dep ⟨v,vt,sat⟩ := (Formula.satisfies_existsMem_iff ..).mp
      ((pr_base_sat_l I k src tx _ _ (.existsMem t hp)).mp ok)
    have ex : Formula.satisfies ρ (.existsE (pr_base_m ψ)) := by
      have vx : M.mem v X := by
        cases t with
        | bound r => exact tx _ (ρ.bound r).property v vt
        | free r => cases ht
      refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨v,vx⟩,(pr_base_sat_l I k src tx _ _ d).mpr ?_⟩
      refine (Formula.closed_env_l ψ c (ρ := (pr_env_l I (hs := src) ρ).push v)
        (funext (Fin.cases rfl (fun _ => rfl)))).mp ?_
      refine (Formula.satisfies_conj_iff ..).mpr ⟨?_,sat⟩
      rw [Formula.satisfies_mem_iff,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
      exact vt
    obtain ⟨z,iz,yes⟩ := sel i ik ρ rv ex
    exact (read d c (h := Fin.cases g h) (Fin.cases gg hg) ik (ρ := ρ.push z)
      (Fin.cases iz rv)).mp yes

end YesMetaZFC.SetTheory.InnerModel
