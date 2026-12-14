import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRelative
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterateTail

/-! # 在任意关系谓词的 Jensen 并类中读回原单测度迭代

相对构造类的传递底集版见 MeasureHistoryRelative。这里保留同一编码谓词 R，
不把它换成带任意真值信息的传递容器。内历史由原可迭代性给出；只对已给
内历史向外传递，再由唯一性确定实际测度和值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {R : M.Domain} (Z : M.Models ZF)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "P" => ja_model_l Z R

theoremₛ Dj_iterate_d.in_predicate_l {D X U i a Y V}
    (hX : Ja_member_d R X) (hU : Ja_member_d R U)
    (it : Dj_iterable_d k D X U) (at' : Dj_iterate_d k D X U i a Y V) :
    Ja_member_d R a ∧ Ja_member_d R Y ∧ Ja_member_d R V := by
  have stage := it.stage_l Z
  have hD := ja_member_ordinal_l Z R stage.ordinal
  let W := ja_model_zf_l Z R
  let l := ZF.modelsKP W
  let e : P.Domain → M.Domain := Subtype.val
  have im := (ja_class_l Z R).inner_l
  have ei : Function.Injective e := im.inj
  have full : ∀ b y, M.mem y (e b) ↔ ∃ x, P.mem x b ∧ e x = y := im.full
  have inner : Dj_iterable_d l (⟨D, hD⟩ : P.Domain) ⟨X, hX⟩ ⟨U, hU⟩ :=
    Dj_iterable_d.reflect_l e ei full W Z (im.dj_stage_l (ZF.models_kpi_l W) K₀
      (d := ⟨D, hD⟩) (x := ⟨X, hX⟩) (u := ⟨U, hU⟩) stage) it
  obtain_dep ⟨β, L, Q, G, K, U', c, R₀, suc, h, at'⟩ := at'
  have hist := (dj_history0_iff_l k).mp h
  have oi := hist.diagram.order.ordinal.mem suc.predecessor_mem
  let i₀ : P.Domain := ⟨i, ja_member_ordinal_l Z R oi⟩
  have oi₀ := (KP.kp_ord_image_l l k e ei full (a := i₀)).mpr oi
  obtain_dep ⟨β₀, ob₀, s₀⟩ := KP.ordinal_successor_l l oi₀
  obtain_dep ⟨L₀, Q₀, G₀, K₁, V₀, h₀⟩ := inner β₀ ob₀
  have eq : e β₀ = β := ((image_successor_iff_l l k.1 e ei full).mp s₀).eq Z.1 suc
  have out := ((dj_history0_iff_l l).mp h₀).image_l l k e ei full
  have out' : Dj_history_d k D X U β (e L₀) (e Q₀) (e G₀) (e K₁) (e V₀) := eq ▸ out
  obtain ⟨_, eqQ, _, eqK, eqV⟩ := out'.unique_l Z hist
  have st : Dj_at_d (e Q₀) (e K₁) (e V₀) i a Y V c R₀ := by simpa only [eqQ, eqK, eqV] using at'
  obtain_dep ⟨_, a₀, Y₀, U₀, _, _, _, _, ea, ey, eu, _, _⟩ := dj_at_pull_l l k e ei full st
  have ha : Ja_member_d R (e a₀) := a₀.property
  have hy : Ja_member_d R (e Y₀) := Y₀.property
  have hv : Ja_member_d R (e U₀) := U₀.property
  exact ⟨ea ▸ ha, ey ▸ hy, eu ▸ hv⟩

end YesMetaZFC.SetTheory.InnerModel
