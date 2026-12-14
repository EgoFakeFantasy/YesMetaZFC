import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreLocalStructure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverReduction

/-! # 在同一张逆坍塌上拉回 τ 处首次完整层

读取指定编号域 ν 的子集，并保持不收集性。这里的低部为整个
H(τ) 的原像，不要求它等于某个小谓词的 Jensen 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw

theoremₛ dj_pull_window_l {a b G P i Y' V' : Core.Domain}
    (m : Lr_map_d k ω B j Φ)
    (level : Dj_low_level_d l a b G P i Y' V') (pow : Core.IsPowerSetOf P a)
    (wb : M.mem ω b.val) (cb : Core.IsCardinal J b) (ab : Core.mem a b)
    (target : Dj_region_d k ω b.val F) (stage : Dj_local_stage_d k ω b.val Y'.val V'.val)
    (xy : Rd_entry_d X Y'.val j) (ef : Rd_entry_d E F j) (move : Rd_entry_d ν a.val j) :
    M.MemberSubset E X ∧ ¬ Dj_collected_d X ν ∧
      ∀ x, M.MemberSubset x ν → (M.mem x X ↔ M.mem x E) := by
  have ex : M.MemberSubset E X := by
    intro x xe
    obtain_dep ⟨y,leg⟩ := m.value_l (m.trans E (m.src_l ef) x xe)
    exact (m.mem_l Z hw leg xy).mpr (stage.2.2.2 y ((target y).mp ((m.mem_l Z hw leg ef).mp xe)))
  obtain ⟨_,no,_⟩ := level.first_side_l Z hw pow
  refine ⟨ex,?_,?_⟩
  · intro hit
    let φ := dj_collected_m (.newest : Term 2) (.bound 1)
    let ρ (u v : M.Domain) : Env M 2 := ⟨Fin.cases u (fun _ => v),fun _ => u⟩
    have sat u v : Formula.satisfies (ρ u v) φ ↔ Dj_collected_d u v := dj_collected_sat_l ..
    have law := m.delta_l Z hw φ (dj_collected_m_freeClosed _ _ rfl rfl)
      (.existsMem _ (.forallMem _ (.imp (.atom ..) (.mem ..))))
      (ρ X ν) (ρ Y'.val a.val) (Fin.cases xy (fun _ => move))
    exact no ((sat _ _).mp (law.mp ((sat _ _).mpr hit)))
  · intro x sub
    refine ⟨fun xx => ?_,ex x⟩
    obtain_dep ⟨y,leg⟩ := m.value_l (m.trans X (m.src_l xy) x xx)
    have law := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1))
      (by simp -implicitDefEqProofs) (.atom ..)
      ⟨Fin.cases x (fun _ => ν),fun _ => x⟩ ⟨Fin.cases y (fun _ => a.val),fun _ => y⟩
      (Fin.cases leg (fun _ => move))
    simp only [Formula.satisfies_subset_iff] at law
    obtainₛ Q,sq := ⟪a.val ×ₖ a.val⟫
    have cy := Y'.property.transitive_l Z ((m.mem_l Z hw leg xy).mp xx)
    exact (m.mem_l Z hw leg ef).mpr ((target y).mpr
      (dj_bounded_hered_l C hw wb cb ab sq cy (.inl (law.mp sub))))

end YesMetaZFC.SetTheory.InnerModel
