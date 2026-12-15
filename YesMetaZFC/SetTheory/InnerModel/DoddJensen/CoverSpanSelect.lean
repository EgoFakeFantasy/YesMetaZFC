import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanChain

/-! # Single-valued core images of a small indexed family -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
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


theoremₛ dj_span_select_l
    (ca : Dj_core_d k ω A) (cf : Dj_core_d k ω f) (cp : Dj_core_d k ω P)
    (cl : Dj_core_d k ω L) (cu : Dj_core_d k ω U)
    (inj : M.IsSetInjectionFromTo I f A B)
    (sm : M.CardinalLessOrEqual I U μ) :
    ∃ D, Dj_core_d k ω D ∧ M.CardinalLessOrEqual I D μ ∧
      ∀ y, M.mem y L → ∀ x, M.mem x A → ∀ v, M.mem v U → Rd_entry_d x v f →
        Rd_entry_d x y P → (∀ z, M.mem z L → Rd_entry_d x z P → z = y) → M.mem y D := by
  let ψ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (rd_entry0_m .newest (.bound 1) (.bound 5))
        (.conj (rd_entry0_m .newest (.bound 2) (.bound 6))
          (Formula.forallMem (.bound 7) (.imp (rd_entry0_m (.bound 1) .newest (.bound 7))
            (Formula.extensionalEq .newest (.bound 3)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))) }
  let ρ : Env M 5 := ⟨fun i => [U,A,f,P,L].get i,fun _ => L⟩
  obtain_dep ⟨D,cd,cut⟩ := cl.sep_l Z hw ψ ρ
    (Fin.cases cu (Fin.cases ca (Fin.cases cf (Fin.cases cp (Fin.cases cl (fun i => i.elim0))))))
  let φ : BinarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m .newest (.bound 1) (.bound 4))
        (.conj (rd_entry0_m .newest (.bound 2) (.bound 5))
          (Formula.forallMem (.bound 6) (.imp (rd_entry0_m (.bound 1) .newest (.bound 6))
            (Formula.extensionalEq .newest (.bound 3)))))) }
  let σ : Env M 4 := ⟨fun i => [A,f,P,L].get i,fun _ => L⟩
  have read y : M.mem y D ↔ M.mem y L ∧ ∃ v, M.mem v U ∧ φ.denote σ y v := by
    rw [cut]
    simp only [ψ,φ,schema_read,Formula.satisfies_existsMem_iff]
    rfl
  have test y v : φ.denote σ y v ↔ ∃ x, M.mem x A ∧ Rd_entry_d x v f ∧
      Rd_entry_d x y P ∧ ∀ z, M.mem z L → Rd_entry_d x z P → z = y := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨r,fn,pick⟩ := ZFC.uniformize_formula_l I C φ σ
    (X := D) (Y := U) (fun x dx => ((read x).mp dx).2)
  obtain_dep ⟨_,i⟩ := sm
  refine ⟨D,cd,ZF.exists_compositionInjection Z I (first := r) ⟨fn,?_⟩ i,
    fun y yl x xa v vu xv xy uniq =>
      (read y).mpr ⟨yl,v,vu,(test _ _).mpr ⟨x,xa,xv,xy,uniq⟩⟩⟩
  intro y z v yv zv
  obtain_dep ⟨x,_,xv,xy,_⟩ := (test _ _).mp (pick _ _ yv)
  obtain_dep ⟨w,_,wv,_,un⟩ := (test _ _).mp (pick _ _ zv)
  obtain rfl := inj.2 _ _ _ xv wv
  exact un _ ((read y).mp (fn.input_mem_of_pairMember yv)).1 xy

end YesMetaZFC.SetTheory.InnerModel
