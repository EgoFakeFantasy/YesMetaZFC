import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveMatrix

/-! # 临界点上的真值守卫

向回读的唯一要求是临界点子集。实际选择只依赖谓词程序在源域
上逐点可满足，源壳与前鼠的其他部分不需有任何包含关系。
-/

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
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (back : ∀ u, M.mem u L → M.MemberSubset u κ → M.mem u X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc back sk ug uid main

theoremₛ Dj_real_d.active_partial_l {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ)
    (cp : φ.FreeClosed) (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∀ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) → Formula.satisfies ρ (.existsE φ) →
      ∃ y : N.Domain, Rd_entry_d i y.val g ∧ Formula.satisfies (ρ.push y) φ := by
  obtain_dep ⟨J,jl,jk,test⟩ := trc h hg (.existsE hp) cp
  have jx := back J jl jk
  obtain_dep ⟨v,_,jv⟩ := (real.principal_inj_l Z main).1.2.2 J jx
  obtain_dep ⟨w,wg,con,_⟩ := ((main.2 _ _).mp jv).2
  let f : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let t i := Term.bound (f i)
  obtain ⟨ψ,p,c,law⟩ := dj_color_if_l Z (src := src) (hp.bind_l t)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed t (fun _ => rfl) φ).mpr cp) 1 2
  let a (ρ : Env N n) i (ik : M.mem i κ) := (ρ.push ⟨J,jx⟩).push ⟨i,sk _ ik⟩
  have read (ρ : Env N n) i (ik : M.mem i κ) z :
      Formula.satisfies ((a ρ i ik).push z) ψ ↔
        (M.mem i J → Formula.satisfies (ρ.push z) φ) :=
    (law _).trans (imp_congr Iff.rfl ((Formula.satisfies_rename _ f φ).trans
      (Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl))))))
  obtain_dep ⟨g,gg,sel⟩ := pick (Fin.cases u (Fin.cases w h)) (Fin.cases ug (Fin.cases wg hg))
    p c (by
      intro i ik
      obtain ⟨ρ,e⟩ := real.env_l Z (src := src) h hg ik
      refine ⟨a ρ i ik,Fin.cases (uid i ik) (Fin.cases (con i ik) e),?_⟩
      by_cases hit : M.mem i J
      · obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp ((test i ik ρ e).mp hit)
        exact ⟨x,(read ρ i ik _).mpr (fun _ => hx)⟩
      · exact ⟨Classical.choice N.nonempty,(read ρ i ik _).mpr (fun h' => False.elim (hit h'))⟩)
  refine ⟨g,gg,fun i ik ρ e yes => ?_⟩
  obtain ⟨σ,is,sat⟩ := sel i ik
  refine ⟨σ.bound 0,is 0,(read ρ i ik _).mp ((Formula.closed_env_l _ c ?_).mp sat)
    ((test i ik ρ e).mpr yes)⟩
  exact funext (Fin.cases rfl (Fin.cases
    (Subtype.ext ((fn0_function_l k (real.functions _ ug)).1.2 i _ _ (is 1) (uid i ik)))
    (Fin.cases (Subtype.ext ((fn0_function_l k (real.functions _ wg)).1.2 i _ _ (is 2) (con i ik)))
      (fun r => Subtype.ext ((fn0_function_l k (real.functions _ (hg r))).1.2
        i _ _ (is r.succ.succ.succ) (e r))))))


theoremₛ Dj_real_d.active_choice_l (tx : M.TransitiveSet X) :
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
    obtain_dep ⟨g,gg,sel⟩ := real.active_partial_l Z (src := src) pick trc back sk ug uid main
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
