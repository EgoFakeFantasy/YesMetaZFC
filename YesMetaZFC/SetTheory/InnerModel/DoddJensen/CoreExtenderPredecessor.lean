import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDiagram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 长超幂前驱中不可能有同时收齐各初段编号的元素

假如单个 D∈H 含每个 ξ<κ 到 v 的某张单射，则其像在新指标 δ
以下也有此性质。取 ξ=κ，所得图是实际的 κ² 码，故会落回
κ 上的原测度层，违背其内部基数性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable {κ v X W δ H T m : M.Domain}

/-- 不要求选择出一张编号表；只需用同一个成员作内部存在量词的界。 -/
theoremₛ Dj_bounded_map_d.no_numbering_panel_l
    (s : Dj_bounded_map_d H T m) (stage : Dj_stage_d κ X W)
    (vk : M.mem v κ) (kd : M.mem κ δ) (km : Rd_entry_d κ δ m) (vm : Rd_entry_d v v m)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X)
    {D} (dh : M.mem D H)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f D ∧ M.IsSetInjectionFromTo I f ξ v) : False := by
  obtain_dep ⟨E, et, de⟩ := s.graph.2.1 D dh
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (co_inj0_m (.bound 1) (.bound 4) .newest))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ ξ, M.mem ξ a → ∃ f, M.mem f b ∧ M.IsSetInjectionFromTo I f ξ c := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      co_inj0_sat_l Z.1, co_inj0_iff_l k]
    rfl
  have tr := s.delta (φ := φ) (.forallMem _ (.existsMem _ (co_inj0_delta_l ..)))
    (by simp -implicitDefEqProofs [φ]) (ρ κ D v) (ρ δ E v) (Fin.cases km (Fin.cases de (fun _ => vm)))
  obtain_dep ⟨f, fe, inj⟩ := (sat δ E v).mp (tr.mp ((sat κ D v).mpr num)) κ kd
  have bound : Ra_bounded_d κ f := by
    refine .inr ?_
    intro p pf
    obtain_dep ⟨x, xk, y, yv, pair⟩ := (fn0_of_function_l k inj.1).1 p pf
    exact ⟨x, xk, y, stage.ordinal.transitive v vk y yv, pair⟩
  exact stage.no_injection_l Z vk (low f (s.target E et f fe) bound) inj

/-- 低码已全在 N，而 N≤H 时，H 不可能严格超过 N。 -/
theoremₛ Dj_bounded_map_d.numbering_level_eq_l {L a b N}
    (s stage vk kd km vm low) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ab : M.MemberSubset a b) (ln : Ja_value_d L a N) (lh : Ja_value_d L b H)
    (same : ∀ u, Ra_bounded_d κ u → (M.mem u N ↔ M.mem u X))
    (number : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v) :
    H = N := by
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | lt | gt
  · exact ja_value_unique_l K lh ln
  · exfalso
    apply s.no_numbering_panel_l Z stage vk kd km vm low (ja_value_mem_l K lt ln lh)
    intro ξ ξk
    obtain_dep ⟨f, fx, inj⟩ := number ξ ξk
    refine ⟨f, (same f (.inr ?_)).mpr fx, inj⟩
    intro p pf
    obtain_dep ⟨x, xx, y, yv, pair⟩ := (fn0_of_function_l k inj.1).1 p pf
    exact ⟨x, stage.ordinal.transitive ξ ξk x xx, y, stage.ordinal.transitive v vk y yv, pair⟩
  · exact (KP.mem_irrefl_d k b (ab b gt)).elim

end YesMetaZFC.SetTheory.InnerModel
