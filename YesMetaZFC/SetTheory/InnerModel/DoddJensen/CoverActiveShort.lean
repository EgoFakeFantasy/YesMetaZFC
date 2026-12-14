import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveNumber

/-! # K-后继支的真实相对新集

短编号的逐项存在排除活跃长幂，因此相对程序必给出一个新的 κ 子集。
居民界只针对两个测度层，不断言这个集合越过共同反射域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω R μ κ X U i Y V D L A B j r : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "P" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))
variable {t : P.Domain}
local_alias "δ" => t.val

theoremₛ Dj_core_d.active_short_l {v}
    (cr : Dj_core_d k ω R) (ct : P.IsCardinal J t) (wt : M.mem ω δ)
    (rel : M.IsSetRelationOn I R κ) (lev : Ja_value_d R δ D)
    (ix : Ja_member_d R X) (iu : Ja_member_d R U) (it : Dj_iterable_d k κ X U)
    (iter : Dj_iterate_d k κ X U i δ Y V)
    (reg : M.IsRegularCardinal I δ) (ld : M.IsLimitOrdinal δ)
    (club : Oc_club_filter_d δ L) (cut : Ra_cut_d L Y V)
    (same : ∀ z, Ra_bounded_d κ z → (M.mem z Y ↔ M.mem z X))
    (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_boundary_tests → p ∈ Φ)
    (xa : Rd_entry_d X A j) (res : M.IsRestrictionOf I r j X)
    (windows : Dj_boundaries_d k δ A) (host : Dj_host_d δ A)
    (s : Dj_frame_d k κ X δ A r) (wf : Dj_long_wf_d k ω κ r δ)
    (vk : M.mem v κ)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v) :
    ∃ z, M.mem z D ∧ M.MemberSubset z κ ∧ ¬ M.mem z Y ∧ ¬ M.mem z X := by
  rcases cr.iterate_power_l C hw ct wt rel lev ix iu it iter reg ld club cut same inf hd
    g read xa res windows host s wf with missing|powered
  · exact missing
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,f,_,_,agree,_,_,_,_,push,_,low⟩ := powered
  have st := it.stage_l Z
  have vx := s.inject.1.input_mem_of_pairMember s.move
  obtain_dep ⟨_,_,lx⟩ := st.level
  have vv : Rd_entry_d v v r := (res.2 v v).mpr
    ⟨(ja_value_trans_l K lx) κ vx v vk,g.fixed v vk⟩
  have bv : Ra_bounded_d κ v := .inl (st.ordinal.transitive v vk)
  have vm := agree v v ((same v bv).mpr (s.inject.1.input_mem_of_pairMember vv)) bv vv
  exact (push.no_short_l Z h st vk g.upper f.move vm low
    (fun u ux b => (same u b).mpr ux) num).elim

end YesMetaZFC.SetTheory.InnerModel
