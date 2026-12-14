import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveShort
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed

/-! # 真子域上的隶属编码只需一个关系谓词

把域 S 标在对角线上，严格边另存于同一张关系表。读取时先在并类中
取得其值域，再删去对角，最后在该类内坍塌。不把 S 当作给定序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ T R S p A : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (ext : Extensional M) in
private set_predicate Dj_off_diag_d / dj_off_diag_m (S q) in M using ext :=
  ⟪¬(∃ i ∈ S, kpair0_sat_l(q,i,i))⟫

theoremₛ dj_active_tag_l (iso : Wc_iso_d S R T p)
    (ok : M.IsOrdinal κ) (sk : M.MemberSubset S κ)
    (law : ∀ i j, Rd_entry_d i j A ↔ M.mem i S ∧ M.mem j S ∧ (i = j ∨ Rd_entry_d i j R))
    (pairs : ∀ q, M.mem q A → ∃ i j, KPair_d M q i j) :
    M.IsSetRelationOn I A κ ∧ Ja_member_d A T := by
  have rel : M.IsSetRelationOn I A κ := by
    refine ⟨pairs,?_⟩
    intro i j h
    obtain ⟨is',js,_⟩ := (law i j).mp h
    exact ⟨sk i is',sk j js⟩
  have ha := ja_relation_self_l Z ok rel
  have hs : Ja_member_d A S := by
    obtain_dep ⟨a,X,oa,lx,ax⟩ := ha
    obtain_dep ⟨B,bx,ran⟩ := (ja_value_closed_l K oa lx).1.exists_l k .range ax ax ax
    have eq : B = S := by
      apply Z.1.eq_of_same_members
      intro j
      rw [ran j]
      exact ⟨fun ⟨i,e⟩ => ((law i j).mp e).2.1,fun h => ⟨j,(law j j).mpr ⟨h,h,.inl rfl⟩⟩⟩
    exact ⟨a,X,oa,lx,eq ▸ bx⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ dj_off_diag_m (.bound 1) .newest
    delta0 := deltaₛ .neg (.existsMem _ (kpair0_delta_l ..)) }
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have read q : φ.denote ρ q ↔ ¬∃ i, M.mem i S ∧ KPair_d M q i i :=
    readₛ dj_off_diag_sat_l Z.1 ..
  obtain_dep ⟨B,hb,cut⟩ := ja_member_separation_l Z ha φ ρ (fun _ => hs)
  have code : Wc_map_d S B T p := by
    refine ⟨iso.transitive,iso.function,iso.onto,?_⟩
    intro i is' x xt ix y yt
    constructor
    · intro yx
      obtain_dep ⟨j,js,jy⟩ := iso.onto y yt
      have own := (iso.member j js i is' y yt x xt jy ix).mpr yx
      obtain_dep ⟨q,tag,qa⟩ := (law j i).mpr ⟨js,is',.inr own⟩
      refine ⟨j,js,⟨q,tag,(cut q).mpr ⟨qa,(read q).mpr ?_⟩⟩,jy⟩
      rintro ⟨v,_,vv⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vv tag
      have eq := iso.function.2.2 _ js y yt x xt jy ix
      exact KP.mem_irrefl_d k x (eq ▸ yx)
    rintro ⟨j,js,⟨q,tag,qb⟩,jy⟩
    obtain ⟨qa,free⟩ := (cut q).mp qb
    rcases ((law j i).mp ⟨q,tag,qa⟩).2.2 with rfl|edge
    · exact ((read q).mp free ⟨j,js,tag⟩).elim
    exact (iso.member j js i is' y yt x xt jy ix).mp edge
  let N := ja_model_l Z A
  let im := (ja_class_l Z A).inner_l
  obtain_dep ⟨U,eq⟩ := wc_recover_l (ja_model_zf_l Z A) Z
    (Subtype.val : N.Domain → M.Domain) im.inj im.full (a := ⟨S,hs⟩) (R := ⟨B,hb⟩) code
  exact ⟨rel,eq ▸ U.property⟩

end YesMetaZFC.SetTheory.InnerModel
