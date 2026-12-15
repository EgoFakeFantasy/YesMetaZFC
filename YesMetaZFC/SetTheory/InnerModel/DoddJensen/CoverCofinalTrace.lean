import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalFailure

/-! # 基关系不必是源层的元素：逐域同一截面足够 -/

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


theoremₛ Dj_bounded_map_d.span_test_l
    (h : Dj_bounded_map_d X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (cy : Dj_core_d k ω Y) (cs : Dj_core_d k ω S)
    (cut : ∀ A B, Rd_entry_d A B q →
      ∃ U V, Rd_entry_d U V q ∧ Ra_cut_d R A U ∧ Ra_cut_d S B V) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (fun x _ => M.mem x R) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .mem (.bound 1) (.bound 2)
    delta0 := deltaₛ .mem .. }
  let ρ (s : M.Domain) : Env M 1 := ⟨fun _ => s,fun _ => s⟩
  have read s x y : φ.denote (ρ s) x y ↔ M.mem x s := readₛ Formula.satisfies_mem_iff ..
  have run : ∀ a b, Rd_entry_d a b q → ∃ G L, Rd_entry_d G L q ∧
      Dj_on_d a G (φ.denote (ρ R)) ∧ Dj_on_d b L (φ.denote (ρ S)) := by
    intro a b ab
    obtain_dep ⟨U,V,uv,cu,cv⟩ := cut a b ab
    obtain_dep ⟨G,L,gl,lo,hi⟩ := h.span_rows_l Z oe lx φ
      (ρ := ρ U) (σ := ρ V) (fun _ => uv) ab
    refine ⟨G,L,gl,fun x xa y ya => ?_,fun x xb y yb => ?_⟩
    · exact (lo x xa y ya).trans ((read U x y).trans
        (((ra_cut_iff_l.mp cu x).trans (and_iff_right xa)).trans (read R x y).symm))
    · exact (hi x xb y yb).trans ((read V x y).trans
        (((ra_cut_iff_l.mp cv x).trans (and_iff_right xb)).trans (read S x y).symm))
  exact (h.span_graph_l C hw cy φ (ρ R) (ρ S) (fun _ => cs) run).congr_l
    (fun x _ y _ => read R x y)

end YesMetaZFC.SetTheory.InnerModel
