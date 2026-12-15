import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOverlap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowProjection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniform
import YesMetaZFC.SetTheory.HereditaryAlgebra
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationAlgebra

/-! # 高 Jensen 层中两张环境关系图的有限域复合上界 -/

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


omit hw in
theoremₛ Ra_high_d.span_pair_l {P Q}
    (hi : Ra_high_d k μ S τ Y) (om : M.IsOrdinal μ)
    (sq : M.IsCartesianProduct I B A A) (small : M.CardinalLessOrEqual I B μ) :
    ∃ T, M.mem T Y ∧ ∀ x, M.mem x A → ∀ y, M.mem y A →
      (∃ z, M.mem z Y ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q) →
        ∃ z, M.mem z T ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q := by
  let φ : BinarySchema 3 := ⟨closedₛ Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 3) (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
      (.conj (rd_entry0_m (.bound 1) (.bound 2) (.bound 5))
        (rd_entry0_m (.bound 2) .newest (.bound 6)))))⟩
  let ρ : Env M 3 := ⟨Fin.cases A (Fin.cases P (fun _ => Q)),fun _ => A⟩
  have read p z : φ.denote ρ p z ↔
      ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ KPair_d M p x y ∧
        Rd_entry_d x z P ∧ Rd_entry_d z y Q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtainₛ D, cut := ⟪p ∈ B | ∃ z ∈ Y, ∃ x ∈ A, ∃ y ∈ A,
    kpair0_sat_l(p,x,y) ∧ rd_entry0_sat_l(x,z,P) ∧ rd_entry0_sat_l(z,y,Q)⟫
  have sub : M.MemberSubset D B := fun p pd => ((cut p).mp pd).1
  obtainₛ _, inj := ⟪D ↪ B⟫ using I via sub
  obtain_dep ⟨f,ff⟩ := small
  have sm := ZF.exists_compositionInjection Z I inj ff
  obtain_dep ⟨T,ty,_,hit⟩ := hi.collect_l C om sm φ ρ (by
    intro p pd
    obtain_dep ⟨_,z,zy,why⟩ := (cut p).mp pd
    exact ⟨z,zy,(read p z).mpr why⟩)
  refine ⟨T,ty,?_⟩
  rintro x xa y ya ⟨z,zy,xz,zy'⟩
  obtain_dep ⟨p,tag⟩ := I.total x y
  have pd := (cut p).mpr ⟨(sq p).mpr ⟨x,xa,y,ya,tag⟩,z,zy,x,xa,y,ya,tag,xz,zy'⟩
  obtain_dep ⟨w,wt,pw⟩ := hit p pd
  obtain_dep ⟨a,_,b,_,ab,aw,wb⟩ := (read p w).mp pw
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag ab
  exact ⟨w,wt,aw,wb⟩

end YesMetaZFC.SetTheory.InnerModel
