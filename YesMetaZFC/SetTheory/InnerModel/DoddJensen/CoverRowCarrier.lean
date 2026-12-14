import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRegion

/-! # 为壳的任一指定目标选一个共同的有界检验载体

以 K 中一个传递闭包的序数呈示作谓词，使指定集合与整个遗传片段
同属一个更大的 Jensen 层。谓词不必固定，亦不要求原测度层以该片段为元素。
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

/-- 这里只对单个集合编码，不要求它的大小低于待考察的 κ。 -/
theoremₛ Dj_core_d.jensen_container_l (cy : Dj_core_d k ω Y) :
    ∃ R b N, Dj_core_d k ω R ∧ M.IsOrdinal b ∧ Ja_value_d R b N ∧ M.mem Y N := by
  let y : K.Domain := ⟨Y,cy⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨T,tc⟩ := ZF.tc_exists_l J W y
  obtain_dep ⟨d,cd,f,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) T
  obtain_dep ⟨R,rel,iso⟩ := wc_pullback_l W tc.1 bij
  have out : M.IsSetRelationOn I R.val d.val := by
    constructor
    · intro p pr
      obtain_dep ⟨x,z,pair⟩ := rel.1 ⟨p,R.property.transitive_l Z pr⟩ pr
      exact ⟨x.val,z.val,image_kpair_l (M := K) (N := M) Subtype.val im.full pair⟩
    · intro x z xz
      obtain_dep ⟨u,v,rfl,rfl,uv⟩ := KP.kp_edge_reflect_l l k Subtype.val im.inj im.full rel.1 xz
      exact ⟨(rel.2 u v uv).1,(rel.2 u v uv).2⟩
  have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cd.1
  obtain_dep ⟨b,N,ob,lev,yn⟩ := ja_relation_seed_l Z od out
    (wc_image_l W.1 Z.1 Subtype.val im.inj im.full iso)
    (show M.mem Y T.val from tc.2.1) (dj_mouse_construct_self_l Z Y)
  exact ⟨R.val,b,N,R.property,ob,lev,yn⟩

/-- 同时预留目标 Y、δ 与 Hδᴷ 为一个更大层中的元素。 -/
theoremₛ dj_row_carrier_l (cy : Dj_core_d k ω Y) {d : K.Domain} (cd : K.IsCardinal J d) :
    ∃ R b N H, Dj_core_d k ω R ∧ M.IsOrdinal b ∧ Ja_value_d R b N ∧
      M.mem Y N ∧ M.mem d.val N ∧ M.mem H N ∧ Dj_region_d k ω d.val H := by
  let y : K.Domain := ⟨Y,cy⟩
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W cd
  obtainₛ P,pair := ⟪{y,d}⟫ via W
  obtainₛ A,add := ⟪{P,H}⟫ via W
  obtain_dep ⟨R,b,N,cr,ob,lev,an⟩ := A.property.jensen_container_l C hw
  have tr := ja_value_trans_l m₀ lev
  have pn := tr A.val an P.val ((add P).mpr (.inl rfl))
  exact ⟨R,b,N,H.val,cr,ob,lev,tr P.val pn Y ((pair y).mpr (.inl rfl)),
    tr P.val pn d.val ((pair d).mpr (.inr rfl)),tr A.val an H.val ((add H).mpr (.inr rfl)),
    dj_region_l Z hw hh⟩

end YesMetaZFC.SetTheory.InnerModel
