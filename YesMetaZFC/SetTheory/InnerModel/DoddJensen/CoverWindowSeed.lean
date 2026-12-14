import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFullCover
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEmbedding

/-! # 任一小初段的像加上有限参数后仍在同次 K 小集合之内 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


theoremₛ Dj_hit_d.window_seed_l {m q σ}
    (inf : M.IsInfiniteCardinal I ω μ) (cy : Dj_core_d k ω Y)
    (hit : Dj_hit_d k ω μ j σ) (fn : M.IsSetFunctionFromTo I m X Y)
    (same : ∀ x, M.mem x σ → ∀ y, Rd_entry_d x y m → Rd_entry_d x y j)
    (qx : M.mem q X) (seed : ∀ x, M.mem x T ↔ M.mem x σ ∨ x = q) :
    ∃ W, Dj_core_d k ω W ∧ M.MemberSubset W Y ∧ M.CardinalLessOrEqual I W μ ∧
      ∀ x, M.mem x T → ∀ y, Rd_entry_d x y m → M.mem y W := by
  obtain_dep ⟨A,ca,sm,range⟩ := hit
  obtain_dep ⟨v,vy,qv⟩ := fn.2.2 q qx
  have im := dj_core_inner_l Z ω
  have z := dj_core_zf_l Z hw
  have l := ZF.modelsKP z
  obtain_dep ⟨P,cut⟩ := KP.intersection_exists_d l ⟨A,ca⟩ ⟨Y,cy⟩
  have sub x : M.mem x P.val ↔ M.mem x A ∧ M.mem x Y := by
    refine ⟨fun xp => (cut ⟨x,P.property.transitive_l Z xp⟩).mp xp,?_⟩
    intro h
    exact (cut ⟨x,ca.transitive_l Z h.1⟩).mpr h
  let d : (dj_core_model_l Z ω).Domain := ⟨v,cy.transitive_l Z vy⟩
  obtainₛ G, put := ⟪P ∪ {d}⟫ via l
  have read : ∀ x, M.mem x G.val ↔ M.mem x P.val ∨ x = v := im.insert_l put
  obtain_dep ⟨_,i⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset P.val A from
    fun x xp => ((sub x).mp xp).1)
  obtain_dep ⟨_,h⟩ := sm
  refine ⟨G.val,G.property,?_,ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I i h) read,?_⟩
  · intro x xg
    exact ((read x).mp xg).elim (fun xp => ((sub x).mp xp).2) (fun e => e.symm ▸ vy)
  intro x xt y xy
  apply (read y).mpr
  rcases (seed x).mp xt with xs | rfl
  · exact .inl ((sub y).mpr ⟨range x xs y (same x xs y xy),fn.output_mem_of_pairMember xy⟩)
  · exact .inr (fn.1.2 _ y v xy qv)


end YesMetaZFC.SetTheory.InnerModel
