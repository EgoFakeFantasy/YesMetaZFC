import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePullWindow
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClub
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank

/-! # η 站的真实 δ 次迭代与编号域子集

源站只要求给定可迭代性，不假定 η 在背景中正则，也不把
K 中的 club 在外面当成可数完备滤子。终站使用 δ 的真实 club。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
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

theoremₛ Dj_hull_map_d.window_iterate_l {a b G P i Y' V' : Core.Domain}
    (m : Dj_hull_map_d k ω μ δ κ B j Φ)
    (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
    (level : Dj_low_level_d l a b G P i Y' V') (pow : Core.IsPowerSetOf P a)
    (wb : M.mem ω b.val) (cb : Core.IsCardinal J b) (ab : Core.mem a b)
    (target : Dj_region_d k ω b.val F) (stage : Dj_local_stage_d k ω b.val Y'.val V'.val)
    (xy : Rd_entry_d X Y'.val j) (ef : Rd_entry_d E F j) (move : Rd_entry_d ν a.val j)
    (image : Rd_entry_d η b.val j) (src : Dj_iterable_d k η X U)
    (sub : M.MemberSubset U X) (club : Oc_club_filter_d δ R)
    (rank : V_d I η D) (ed : M.MemberSubset E D) :
    ∃ c T W, M.IsOrdinal c ∧ Ja_value_d R c T ∧ Ra_cut_d R T W ∧
      Dj_iterate_d k η X U δ δ T W ∧ Dj_iterable_d k δ T W ∧
      M.MemberSubset E T ∧ ¬ Dj_collected_d T ν ∧
      ∀ x, M.MemberSubset x ν → (M.mem x T ↔ M.mem x E) := by
  have h := m.toLr_map_d
  obtain ⟨ex,no,agree⟩ := dj_pull_window_l C hw h level pow wb cb ab target stage xy ef move
  have ve := (h.mem_l Z hw move image).mpr ab
  have oe := (src.stage_l Z).ordinal
  obtainₛ _,inc := ⟪X ↪ B⟫ using I via (h.trans X (h.src_l xy))
  obtain_dep ⟨_,size⟩ := m.size
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨T',W',p,it,cut,c',ord,lev⟩ := src.regular_iterate_l C hw
    (ZFC.hartogs_regular_l I C hw inf hd) wd md (ZF.exists_compositionInjection Z I inc size) club
  refine ⟨c',T',W',ord,lev,cut,p,it,?_,fun h' => no ((p.collected_l Z hw sub ve).mpr h'),?_⟩
  · exact fun x xe => (p.low_rank_l Z (.inr rfl) rank x (ed x xe)).mp (ex x xe)
  · intro x xv
    exact (p.subsets_l Z (fun y h' => oe.transitive ν ve y (xv y h'))).symm.trans (agree x xv)

end YesMetaZFC.SetTheory.InnerModel
