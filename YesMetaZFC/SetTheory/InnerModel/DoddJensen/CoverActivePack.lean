import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveTag

/-! # 在同一遗传片段内合并真子域与隶属编码

只用闭包内的实际积和有界分离。没有预设整个幂集存在，也没有假设
给定的 Wc 同构是以序数为定义域或是原片段内的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ T R S p E : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (ext : Extensional M) in
private set_predicate Dj_tagged_edge_d / dj_tagged_edge_m (S R q) in M using ext :=
  ⟪∃ i ∈ S, ∃ j ∈ S, kpair0_sat_l(q,i,j) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,j) ∨ rd_entry0_sat_l(i,j,R))⟫

theoremₛ dj_active_pack_l (iso : Wc_iso_d S R T p)
    (ok : M.IsOrdinal κ) (sk : M.MemberSubset S κ)
    (se : M.mem S E) (re : M.mem R E) (cl : Rd_closed_d E)
    (sep : ∀ {D}, M.mem D E → ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n),
      (∀ i, M.mem (ρ.bound i) E) → ∃ V, M.mem V E ∧ ∀ x, M.mem x V ↔ M.mem x D ∧ φ.denote ρ x) :
    ∃ A, M.mem A E ∧ M.IsSetRelationOn I A κ ∧ Ja_member_d A T := by
  obtain_dep ⟨Q,qe,sq⟩ := ja_prod_l k cl se se
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ dj_tagged_edge_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.disj (.atom ..) (rd_entry0_delta_l ..)))) }
  let ρ : Env M 2 := ⟨Fin.cases S (fun _ => R),fun _ => S⟩
  have law q : φ.denote ρ q ↔ Dj_tagged_edge_d S R q := readₛ dj_tagged_edge_sat_l Z.1 ..
  obtain_dep ⟨A,ae,cut⟩ := sep qe φ ρ (Fin.cases se (fun _ => re))
  refine ⟨A,ae,dj_active_tag_l Z iso ok sk ?_ ?_⟩
  · intro i j
    constructor
    · rintro ⟨q,tag,qa⟩
      obtain_dep ⟨u,us,v,vs,tag',edge⟩ := (law q).mp ((cut q).mp qa).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨us,vs,edge⟩
    rintro ⟨is',js,edge⟩
    obtain_dep ⟨q,tag⟩ := I.total i j
    exact ⟨q,tag,(cut q).mpr ⟨(sq q).mpr ⟨i,is',j,js,tag⟩,
      (law q).mpr ⟨i,is',j,js,tag,edge⟩⟩⟩
  intro q qa
  obtain_dep ⟨i,_,j,_,tag⟩ := (sq q).mp ((cut q).mp qa).1
  exact ⟨i,j,tag⟩

end YesMetaZFC.SetTheory.InnerModel
