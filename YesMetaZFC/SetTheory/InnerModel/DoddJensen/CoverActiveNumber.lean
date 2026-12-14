import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveAlternative
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPredecessor

/-! # 活跃长幂的 Π₂ 闭合排除逐项小编号

这里不要求所有短编号被同一个源层成员收集。对每个 ξ∈κ 单独取得
见证后，以相对活跃长幂的全称存在保持转到 δ，再取 ξ=κ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ v c H R E d T S V δ m X U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c H R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1

theoremₛ Dj_table_push_d.no_short_l
    (push : Dj_table_push_d k src dst m)
    (s : Dj_bounded_map_d H T m) (stage : Dj_stage_d κ X U)
    (vk : M.mem v κ) (kd : M.mem κ δ) (km : Rd_entry_d κ δ m) (vm : Rd_entry_d v v m)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X)
    (back : ∀ u, M.mem u X → Ra_bounded_d κ u → M.mem u H)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v) : False := by
  have bounded {a f} (le : M.MemberSubset a κ) (inj : M.IsSetInjectionFromTo I f a v) :
      Ra_bounded_d κ f := by
    refine .inr ?_
    intro p pf
    obtain_dep ⟨x, xa, y, yv, pair⟩ := (fn0_of_function_l k inj.1).1 p pf
    exact ⟨x, le x xa, y, stage.ordinal.transitive v vk y yv, pair⟩
  obtain ⟨kh,dt⟩ := s.graph.bound_l km
  obtain ⟨vh,vt⟩ := s.graph.bound_l vm
  let ρ : Env N 2 := ⟨Fin.cases ⟨κ,kh⟩ (fun _ => ⟨v,vh⟩),fun _ => ⟨κ,kh⟩⟩
  let η : Env P 2 := ⟨Fin.cases ⟨δ,dt⟩ (fun _ => ⟨v,vt⟩),fun _ => ⟨δ,dt⟩⟩
  let p : Formula 1 4 := .imp (.mem (.bound 1) (.bound 2))
    (co_inj0_m (.bound 1) (.bound 3) .newest)
  have dp : p.IsDelta0 := .imp (.mem ..) (co_inj0_delta_l ..)
  have cp : p.FreeClosed := ⟨⟨rfl,rfl⟩,by simp -implicitDefEqProofs⟩
  let φ : Formula 1 3 := .existsE (pr_base_m p)
  have hp : Pr_sigma1_d φ := .existsE (.bounded (.pure dp))
  have cf : φ.FreeClosed := pr_base_closed_l p cp
  have all (x : N.Domain) : Formula.satisfies (ρ.push x) φ := by
    have choose : ∃ f, M.mem f H ∧ (M.mem x.val κ → M.IsSetInjectionFromTo I f x.val v) := by
      by_cases xk : M.mem x.val κ
      · obtain_dep ⟨f,fx,inj⟩ := num x.val xk
        exact ⟨f,back f fx (bounded (stage.ordinal.transitive x.val xk) inj),fun _ => inj⟩
      exact ⟨κ,kh,fun h => (xk h).elim⟩
    obtain_dep ⟨f,fh,law⟩ := choose
    refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨f,fh⟩,
      (pr_base_sat_l I k src s.source _ p dp).mpr ?_⟩
    simp only [p,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      co_inj0_sat_l Z.1,co_inj0_iff_l k]
    exact law
  obtain ⟨y,fy⟩ := (Formula.satisfies_exists_iff ..).mp
    (push hp cf ρ η (Fin.cases km (fun _ => vm)) all ⟨κ,s.target δ dt κ kd⟩)
  have read := (pr_base_sat_l I k dst s.target _ p dp).mp fy
  simp only [p,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    co_inj0_sat_l Z.1,co_inj0_iff_l k] at read
  have inj : M.IsSetInjectionFromTo I y.val κ v := read kd
  exact stage.no_injection_l Z vk (low y.val y.property (bounded (fun _ h => h) inj)) inj

end YesMetaZFC.SetTheory.InnerModel
