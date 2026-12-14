import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProgram

/-! # 实际迭代层的首次程序缺口回到 Jδ[R]

若第一投影不高于 κ，给出 Jδ[R] 中、原层所无的真子集。这里绝不把
Jδ[R] 自动等同于较短的 Jη[R]，也不把迭代层上的程序缺口推广为
整个后继层上的任意新关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω R κ X U i Y V D c E β x : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "P" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))
variable {t : P.Domain}
    (cr : Dj_core_d k ω R) (ct : P.IsCardinal J t) (wt : M.mem ω t.val) (kd : M.mem κ t.val)
    (rel : M.IsSetRelationOn I R κ) (lev : Ja_value_d R t.val D)
    (ix : Ja_member_d R X) (iu : Ja_member_d R U) (it : Dj_iterable_d k κ X U)
    (iter : Dj_iterate_d k κ X U i t.val Y V) (src : Spred_d I c Y V E)
include hw cr ct wt kd rel lev ix iu it iter src

theoremₛ Dj_core_d.iterate_program_l (ob : M.IsOrdinal β) (bk : M.MemberSubset β κ)
    (query : Ra_s1_subset_d I ω c Y β x) : M.mem x D := by
  have st := iter.stage_l
  obtain_dep ⟨a,oa,ly⟩ := st.level
  have ky := (ja_value_trans_l K ly) _ st.index _ kd
  have sub : M.MemberSubset β Y := fun z zb => (ja_value_trans_l K ly) _ ky _ (bk _ zb)
  obtain ⟨_,iy,iv⟩ := iter.in_predicate_l Z ix iu it
  have xR := iy.activated_l Z hw oa ly src iv (ja_member_ordinal_l Z R ob) sub query
  apply (cr.predicate_part_l C hw wt ct kd lev rel x).mpr
  refine ⟨?_,xR⟩
  have cx : Dj_core_d k ω x := by
    obtain_dep ⟨α,B,ord,val,mem⟩ := xR
    exact (cr.jensen_l Z hw ord val).transitive_l Z mem
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,spec⟩ := query
  let v : P.Domain := ⟨κ,t.property.transitive_l Z kd⟩
  obtainₛ Q,sq := ⟪κ ×ₖ κ⟫
  exact dj_bounded_hered_l C hw wt ct (v := v) kd sq cx
    (.inl fun z zx => bk z ((spec z).mp zx).1)

theoremₛ Dj_core_d.iterate_projectum_l
    (proj : Ra_pr1_d k ω c Y β)
    (codes : ∀ z, M.mem z X → M.MemberSubset z κ → M.mem z Y) :
    M.mem κ β ∨ ∃ z, M.mem z D ∧ M.MemberSubset z κ ∧ ¬ M.mem z Y ∧ ¬ M.mem z X := by
  by_cases kb : M.mem κ β
  · exact .inl kb
  have ok := iter.stage_l.ordinal.mem kd
  have bk : M.MemberSubset β κ := by
    rcases KP.ordinal_trichotomy_l k proj.1 ok with eq|lt|gt
    · exact eq ▸ fun _ h => h
    · exact ok.transitive _ lt
    exact (kb gt).elim
  obtain_dep ⟨z,miss,query⟩ := proj.2.1
  have zd := cr.iterate_program_l C hw ct wt kd rel lev ix iu it iter src proj.1 bk query
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,spec⟩ := query
  have small : M.MemberSubset z κ := fun a az => bk a ((spec a).mp az).1
  exact .inr ⟨z,zd,small,miss,fun zx => miss (codes z zx small)⟩

end YesMetaZFC.SetTheory.InnerModel
