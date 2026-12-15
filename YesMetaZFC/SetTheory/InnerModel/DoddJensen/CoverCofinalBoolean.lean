import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalLogic

/-! # 小窗同步关系在交、补与转置下封闭 -/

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


theoremₛ Dj_bounded_map_d.span_inter_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X) (cy : Dj_core_d k ω Y)
    (rp : Dj_span_sync_d k ω q P) (rq : Dj_span_sync_d k ω q Q) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (fun x y => Rd_entry_d x y P ∧ Rd_entry_d x y Q) := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (rd_entry0_m (.bound 1) .newest (.bound 2))
      (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..) }
  refine h.span_point_l C hw oe lx cy rp rq φ
    (fun P Q x y => Rd_entry_d x y P ∧ Rd_entry_d x y Q) ?_ (fun _ _ _ _ _ _ a _ b => and_congr a b)
  intro ρ x y
  simp only [φ,schema_read,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
  rfl

theoremₛ Dj_bounded_map_d.span_compl_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X) (cy : Dj_core_d k ω Y)
    (rp : Dj_span_sync_d k ω q P) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (fun x y => ¬ Rd_entry_d x y P) := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .neg (rd_entry0_m (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ .neg (rd_entry0_delta_l ..) }
  refine h.span_point_l C hw oe lx cy rp rp φ
    (fun P _ x y => ¬ Rd_entry_d x y P) ?_ (fun _ _ _ _ _ _ a _ _ => not_congr a)
  intro ρ x y
  simp only [φ,schema_read,Formula.satisfies_neg_iff,rd_entry0_sat_l Z.1]
  rfl

theoremₛ Dj_bounded_map_d.span_flip_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X) (cy : Dj_core_d k ω Y)
    (rp : Dj_span_sync_d k ω q P) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (fun x y => Rd_entry_d y x P) := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  refine h.span_point_l C hw oe lx cy rp rp φ
    (fun P _ x y => Rd_entry_d y x P) ?_ (fun _ _ _ _ _ _ _ b _ => b)
  intro ρ x y
  simp only [φ,schema_read,rd_entry0_sat_l Z.1]
  rfl

end YesMetaZFC.SetTheory.InnerModel
