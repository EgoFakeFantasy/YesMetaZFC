import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRestriction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingPredicate

/-! # 任意迟选小基在反射壳高度以内的 Jensen 截断 -/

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


variable {ζ x y r : M.Domain} {t : Core.Domain}

theoremₛ Lr_map_d.span_cut_l
    (m : Lr_map_d k ω B j Φ) (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (et : Rd_entry_d η t.val j)
    (re : M.mem ζ η) (rs : Rd_entry_d R S j)
    (rel : M.IsSetRelationOn I R ζ) (cs : Dj_core_d k ω S)
    (lx : Ja_value_d R η X)
    (ob : M.IsOrdinal b) (bb : M.mem b B) (lu : Ja_value_d R b U) (xu : M.mem x U) :
    ∃ y, Rd_entry_d x y j ∧ Dj_core_d k ω y ∧
      (M.mem x X ↔ Dj_hered_d k ω t.val y) := by
  obtain_dep ⟨v,mv⟩ := m.value_l (m.trans η (m.src_l et) ζ re)
  have vt := (m.mem_l Z hw mv et).mp re
  have high := Lr_map_d.window_square_l C hw m mv rs rel
  obtain_dep ⟨Y,xy,ly⟩ := lr_moving_map_l Z hw read rs m et lx
  obtain_dep ⟨a,ba⟩ := m.value_l bb
  obtain_dep ⟨V,uv,lv⟩ := lr_moving_map_l Z hw read rs m ba lu
  obtain_dep ⟨u,xu'⟩ := m.value_l (m.trans U (m.src_l uv) x xu)
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have oa := map.ordinal_l Z hw m.trans tr src dst ba ob
  have uv' := (m.mem_l Z hw xu' uv).mp xu
  have inside := cs.predicate_part_l C hw wt ct vt ly high u
  refine ⟨u,xu',(cs.jensen_l Z hw oa lv).transitive_l Z uv',?_⟩
  rw [m.mem_l Z hw xu' xy,inside]
  exact ⟨And.left,fun h => ⟨h,a,V,oa,lv,uv'⟩⟩

theoremₛ Lr_map_d.span_interior_l
    (m : Lr_map_d k ω B j Φ) (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (et : Rd_entry_d η t.val j)
    (re : M.mem ζ η) (rs : Rd_entry_d R S j)
    (rel : M.IsSetRelationOn I R ζ) (cs : Dj_core_d k ω S)
    (lx : Ja_value_d R η X)
    (ob : M.IsOrdinal b) (bb : M.mem b B) (lu : Ja_value_d R b U) (xu : M.mem x U)
    (ue : M.mem r η) (low : Ra_bounded_d r x) : M.mem x X := by
  obtain_dep ⟨y,xy,cy,cut⟩ := Lr_map_d.span_cut_l C hw m read wt ct et re rs rel cs lx ob bb lu xu
  obtain_dep ⟨v,rv⟩ := m.value_l (m.trans η (m.src_l et) r ue)
  have vt := (m.mem_l Z hw rv et).mp ue
  let φ := ra_bounded_m (.newest : Term 2) (.bound 1)
  let ρ (q u : M.Domain) : Env M 2 := ⟨Fin.cases q (fun _ => u),fun _ => q⟩
  have sat q u : Formula.satisfies (ρ q u) φ ↔ Ra_bounded_d q u := ra_bounded_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
    (ρ r x) (ρ v y) (Fin.cases rv (fun _ => xy))
  obtainₛ P, prod := ⟪v ×ₖ v⟫
  let w : Core.Domain := ⟨v,t.property.transitive_l Z vt⟩
  exact cut.mpr (dj_bounded_hered_l C hw wt ct (v := w) vt prod cy
    ((ra_bounded_iff_l prod).mp ((sat v y).mp (eq.mp ((sat r x).mpr low)))))

end YesMetaZFC.SetTheory.InnerModel
