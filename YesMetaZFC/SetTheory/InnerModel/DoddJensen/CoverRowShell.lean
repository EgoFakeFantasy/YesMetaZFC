import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCoordinates

/-! # 对未固定谓词的共同层读回有限反射壳

本节不要求临界点固定关系谓词，只保留输入层对输出层的 Δ₀ 映射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A σ T T' e e' z i R L N a X Y r : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "m₀" => ZF.models_kpi_l Z
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

noncomputable def dj_row_formula_l : Lr_formula :=
  ⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩

variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include g

theoremₛ Dj_lift_d.row_frame_l {R' b H H'}
    (read : dj_row_formula_l ∈ Φ) (rr : Rd_entry_d R R' j) (ab : Rd_entry_d a b j)
    (ob : M.IsOrdinal b) (target : Ja_value_d R' b N)
    (dn : M.mem δ N) (ht : Rd_entry_d H H' j) (hn : M.mem H' N) :
    ∃ L r, M.IsOrdinal a ∧ Ja_value_d R a L ∧ Rd_entry_d L N j ∧
      M.IsRestrictionOf I r j L ∧ Dj_frame_d k κ L δ N r ∧ Rd_entry_d H H' r := by
  let m := g.toLr_map_d
  let D := rt_model_l B m.ne_l
  let q : D.Domain := ⟨R,m.src_l rr⟩
  let t : D.Domain := ⟨a,m.src_l ab⟩
  obtain_dep ⟨L,lev⟩ := ja_value_exists_l m.native q t
  have low : Ja_value_d R a L.val := Ja_value_d.image_l (M := D) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := q) (a := t) (Y := L) lev
  obtain_dep ⟨N',ln⟩ := m.value_l L.property
  let ρ : Env D 3 := ⟨Fin.cases q (Fin.cases t (fun _ => L)),fun _ => q⟩
  let σ : Env M 3 := ⟨Fin.cases R' (Fin.cases b (fun _ => N')),fun _ => R'⟩
  have eq := m.sat_l Z hw read ρ σ (Fin.cases rr (Fin.cases ab (fun _ => ln)))
  have high : Ja_value_d R' b N' := (ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mp
    (eq.mp ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr lev))
  obtain rfl := ja_value_unique_l m₀ high target
  have ord := m.delta_l Z hw (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l ..) ⟨fun _ => a,fun _ => a⟩ ⟨fun _ => b,fun _ => b⟩ (fun _ => ab)
  have oa : M.IsOrdinal a := (KP.ord0_sat_l k ..).mp (ord.mpr ((KP.ord0_sat_l k ..).mpr ob))
  have kl := (m.mem_l Z hw g.move ln).mpr dn
  obtainₛ r,res := ⟪j ↾ L.val⟫ using I
  have fn : M.IsSetInjectionFromTo I r L.val N' := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := m.graph
    have rr' := fn0_of_function_l k (res.isSetFunctionFromTo map.1.1 (m.trans _ L.property))
    constructor
    · exact fn0_function_l k (rr'.retarget_l (fun x y xy =>
        (m.mem_l Z hw ((res.2 x y).mp xy).2 ln).mp ((res.2 x y).mp xy).1))
    · intro x z y xy zy
      exact m.inj_l ((res.2 x y).mp xy).2 ((res.2 z y).mp zy).2
  refine ⟨L.val,r,oa,low,ln,res,⟨(res.2 κ δ).mpr ⟨kl,g.move⟩,fn,
    (ja_value_closed_l m₀ oa low).1,?_,fun _ h => ja_separation_l Z oa low h,
    fun φ ρ => ja_uniform_l Z oa low kl kl φ ρ⟩,
    (res.2 H H').mpr ⟨(m.mem_l Z hw ht ln).mpr hn,ht⟩⟩
  intro n p dp cp u v par
  exact m.delta_l Z hw p cp dp u v (fun i => ((res.2 _ _).mp (par i)).2)

end YesMetaZFC.SetTheory.InnerModel
