import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSuccessorShift

/-! # 长比较中遗漏码后继的实际前驱

比较时必须使用从整个后继层出发的箭头，不能把前驱本身的迭代
等同于此箭头下的像。以下上界在共同的末端谓词下成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

/-- P 的每个真初段都包含在 i(H) 内，i 取自 J 的同一次实际历史。 -/
theoremₛ Dj_iterate_d.predecessor_l {ω δ θ J U P R F H a}
    (hw : M.IsOmega ω) (u' : Dj_iterate_d k δ J U θ θ P R)
    (gu : M.MemberSubset U J) (hh : Ja_value_d U a H) (oa : M.IsOrdinal a)
    (step : Ja_step_d U H J) (cp : Ra_cut_d F P R) :
    ∃ i H' b c, Dj_shift_d Z δ δ J U θ P R i ∧ Rd_entry_d H H' i ∧
      M.IsOrdinal b ∧ M.SuccessorOf c b ∧ Ja_value_d F b H' ∧ Ja_step_d F H' P ∧
      Ja_value_d F c P ∧
      (∀ e B, M.IsOrdinal e → Ja_value_d F e B → M.mem B P → M.MemberSubset B H') := by
  have dst := u'.stage_l
  obtain_dep ⟨_, _, _, _, _, _, _, _, suc, rec, top⟩ := u'
  have h := (dj_history0_iff_l k).mp rec
  obtainₛ o, zero := ⟪∅[M]⟫
  have da := suc.predecessor_mem
  have oz := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨θ, da⟩ zero
  obtain_dep ⟨_, _, so⟩ := h.root_at_l ⟨θ, da⟩ zero
  obtain_dep ⟨i, oi⟩ := h.map_l oz da ((h.diagram.order.ordinal.compare_eq_l Z.1 oz da).imp_right
    (fun t => t.resolve_right (zero θ)))
  have shift : Dj_shift_d Z δ δ J U θ P R i := h.shift_l Z hw gu oi so top (fun _ t => t)
  have src := (h.stages _ _ _ _ _ _ so).1
  have rp : M.MemberSubset R P := fun t ht => (cp.1 t ht).1
  obtain_dep ⟨H', hh', ⟨b, ob, lb⟩, next⟩ :=
    shift.successor_image_l Z hw src dst gu rp ⟨a, oa, hh⟩ step
  have same t (tp : M.mem t P) : M.mem t R ↔ M.mem t F :=
    ⟨fun ht => (cp.1 t ht).2, cp.2 t tp⟩
  have tp := ja_step_trans_l K (ja_value_trans_l K lb) next
  have lb' := ja_value_congr_l K ob lb fun t ht => same t ((ja_step_spec_l K next).2.1 t ht)
  have next' := ja_step_congr_l K next fun z zp t tz => same t (tp z zp t tz)
  obtain_dep ⟨c, oc, bc⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨P', lp⟩ := ja_value_exists_l K F c
  obtain rfl := ja_step_unique_l K next' (ja_successor_l K ob bc lb' lp)
  refine ⟨i, H', b, c, shift, hh', ob, bc, lb', next', lp, ?_⟩
  intro e B oe lB bp
  have ec := ra_level_lt_l K oc oe lp lB bp
  have eb : M.MemberSubset e b := ((bc e).mp ec).elim (ob.transitive e)
    (fun eq => (Z.1.eq_of_same_members e b eq) ▸ fun _ h => h)
  exact ja_value_mono_l K eb lB lb'

end YesMetaZFC.SetTheory.InnerModel
