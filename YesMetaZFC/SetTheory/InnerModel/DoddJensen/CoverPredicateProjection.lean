import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMapTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCoding
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderProjection

/-! # 严格低于临界点的首漏基数：δ 上的单坐标归并

此分支 δ = v⁺ᴷ，v 固定。把 Hδᴷ 的真实编号图读入 Jδ[R]，再从
Jκ[R] 在 Jη[R] 中的像统一取出投影。每一条内部可数列的全支撑均可
由一个坐标生成，故全 K 代表的长扩张良基性等价于单坐标良基性。
不能把这个判据用于 v=κ 的分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η τ i R L N B j A a X Y r ξ ζ : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (s : Dj_predicate_gap_d k ω δ κ η τ j i R L N a X Y)
  (res : M.IsRestrictionOf I r j L) (base : Dj_frame_d k κ L δ N r)
  {v d : D.Domain} (wv : M.mem ω v.val) (vk : M.mem v.val κ)
  (nd : D.IsHartogsNumber J d v) (eq : d.val = δ)
  (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
include hw g s res base wv vk nd eq inf hd

/-- 为每个 ξ<δ 取一族投影，值逐一覆盖 ξ。 -/
theoremₛ Dj_predicate_gap_d.project_l (xd : M.mem ξ δ) (zx : M.mem ζ ξ) :
    ∃ p, Dj_proj_d κ r ξ ζ p := by
  subst δ
  have vd := hd.1.transitive κ g.upper v.val vk
  have wd := hd.1.transitive _ vd ω wv
  have ld := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
  have id' := hd.1.transitive κ g.upper i s.index
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K R κ
  obtain_dep ⟨T,ht,lt⟩ := s.levels g.move lh
  have hl := ja_value_mem_l K g.above lh s.source
  have fixed x (xk : M.mem x κ) :=
    (res.2 x x).mpr ⟨ja_value_ordinals_l K g.height s.source x
      (g.height.transitive _ g.above x xk),g.fixed x xk⟩
  apply base.project_below_l Z ((res.2 H T).mpr ⟨hl,ht⟩) g.height s.source g.limit.1
    (fixed _ vk) (fun _ iv => fixed _ (g.limit.1.transitive _ vk _ iv)) _ xd zx
  have cd := nd.isCardinal W J
  obtain_dep ⟨Q,hq⟩ := ZF.h_exists_l J W cd
  have reg := s.pred.level_l C hw wd cd id' lt (fun _ h => h)
  have same x := (reg x).trans (dj_region_l Z hw hq x).symm
  intro x dx
  obtain_dep ⟨f,fq,inj⟩ := dj_region_number_l Z hw wv vd ld nd hq
    ((same x).mp (ja_value_ordinals_l K hd.1 lt x dx))
  exact ⟨f,(same f).mpr fq,inj⟩

/-- 此处需要所有单坐标上的全部 K 代表，不只是源层内部的函数。 -/
theoremₛ Dj_predicate_gap_d.singleton_iff_l :
    Dj_long_wf_d k ω κ r δ ↔
      ∀ u, M.mem u δ → ∀ P, (∀ x, M.mem x P ↔ x = u) → Dj_long_wf_d k ω κ r P := by
  have cl := s.pred.2.1.jensen_l Z hw g.height s.source
  exact base.singletons_iff_l C hw cl inf hd
    (fun _ xd _ zx => s.project_l C hw g res base wv vk nd eq inf hd xd zx)

end YesMetaZFC.SetTheory.InnerModel
