import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowCarrier
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowShell
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCoding

/-! # 通过共同 Jensen 段把全长良基性送回指定原像

任一预先指定的 K 目标 Y 均可使用。本节只在较大检验层 N 中要求 Hδᴷ
是元素；即便 Y 为活动测度层，也不对 Y 添加如此封闭性。所有原像和坐标
都来自同一个壳，比较用的关系是原图上的关系。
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

variable (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)
include inf wm hd

theoremₛ Dj_lift_d.row_project_l {H H' : M.Domain} {v : K.Domain}
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (nd : K.IsHartogsNumber J d v) (vk : M.mem v.val κ)
    (oa : M.IsOrdinal a) (lev : Ja_value_d R a L) (ht : Rd_entry_d H H' r)
    (reg : Dj_region_d k ω δ H') (res : M.IsRestrictionOf I r j L)
    (base : Dj_frame_d k κ L δ N r) :
    ∀ ξ, M.mem ξ δ → ∀ ζ, M.mem ζ ξ → ∃ p, Dj_proj_d κ r ξ ζ p := by
  have im := dj_core_inner_l Z ω
  have vd := hd.1.transitive κ g.upper _ vk
  have lim := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
  have ld := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := d)).mpr lim
  have wv : M.mem ω v.val := by
    obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
    have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
    have low : K.mem o v := by
      apply Classical.byContradiction
      intro h
      let m : K.Domain := ⟨μ,dj_core_ordinal_l Z μ inf.1.1⟩
      have cm := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := m) inf.1
      have md : K.mem m d := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ z => z))
      have om : K.mem o m := Eq.mpr (congrArg (fun t => M.mem t μ) eq) wm
      have vm : K.mem v m := by
        rcases KP.ordinal_trichotomy_l l (ho.isOrdinal l) (nd.1.mem vd) with same | lt | gt
        · exact same ▸ om
        · exact (h lt).elim
        · exact cm.1.transitive o om v gt
      exact ZF.cardinal_not_le_member_l J W cm vm ((nd.2 m cm.1).mp md)
    exact Eq.mp (congrArg (fun t => M.mem t v.val) eq) low
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed x (xk : M.mem x κ) :=
    (res.2 x x).mpr ⟨ja_value_trans_l m₀ lev κ kl x xk,g.fixed x xk⟩
  obtain_dep ⟨S,hs⟩ := ZF.h_exists_l J W (nd.isCardinal W J)
  have eq := Z.1.eq_of_same_members H' S.val fun x =>
    (reg x).trans (dj_region_l Z hw hs x).symm
  subst H'
  intro ξ xd ζ zx
  apply base.project_below_l Z ht oa lev g.limit.1 (fixed _ vk)
    (fun _ iv => fixed _ (g.limit.1.transitive _ vk _ iv)) _ xd zx
  intro x dx
  exact dj_region_number_l Z hw (d := v) (t := d) wv vd lim nd hs
    (ZF.h_ordinal_l J W ld hs (α := ⟨x,dj_core_ordinal_l Z x (hd.1.mem dx)⟩) dx)


variable {D₀ W₀ : M.Domain} (bad : Dj_failure_d k ω μ τ W₀)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I D₀ μ) (cy : Dj_core_d k ω Y)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : K.Domain)
include bad no extra cy

/-- 先预留有限多个参数，再取主线所需的任意壳。所用 φ 仅为 Jensen 层值公式。
Hδᴷ 和 Y 同时作为大层的元素，整个检验只需 j 的这一张图。 -/
theoremₛ Dj_failure_d.row_lift_l :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        ∀ ⦃v : K.Domain⦄, K.IsHartogsNumber J d v → M.mem v.val κ → Dj_prior_d k ω v.val A →
          Lr_wide_d ω κ → Lr_wide_d ω v.val → (K.IsHartogsNumber J t d → Lr_wide_d ω η) →
          ∀ ⦃X r⦄, Rd_entry_d X Y j → M.IsRestrictionOf I r j X → Dj_long_wf_d k ω κ r δ := by
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  obtain_dep ⟨P,b,N,H',cp,ob,lev,yn,dn,hn,reg⟩ := dj_row_carrier_l C hw cy cd
  obtain_dep ⟨u,T',e',D₁,nu,us,pow,ct,ce,num,sm,sub,rows⟩ :=
    bad.row_reserve_l C hw inf wm hd no extra
  obtainₛ D₂,add := ⟪D₁ ∪ {P}⟫
  obtainₛ D₃,put := ⟪D₂ ∪ {b}⟫
  obtainₛ D,tag := ⟪D₃ ∪ {H'}⟫
  have small := ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf sm add) put) tag
  have keep y hy := (tag y).mpr (.inl ((put y).mpr (.inl hy)))
  have keep' y hy := keep y ((add y).mpr (.inl hy))
  refine ⟨D,small,fun y hy => keep' y (sub y hy),?_⟩
  intro κ η B j A Φ g read hit v nd vk prior wk wv wide X r xy xr
  obtain_dep ⟨σ,T,e,su,tt,ee,cof⟩ := rows g (fun y hy => hit y (keep' y hy))
  have ws : Lr_wide_d ω σ := by
    rcases cof with ⟨rfl,ut⟩ | ok
    · have same : u = t := Subtype.ext ut
      exact wide (same ▸ nu)
    · exact ok
  obtain_dep ⟨R,rp⟩ := hit P (keep P ((add P).mpr (.inr rfl)))
  obtain_dep ⟨a,ab⟩ := hit b ((tag b).mpr (.inl ((put b).mpr (.inr rfl))))
  obtain_dep ⟨H,hh⟩ := hit H' ((tag H').mpr (.inr rfl))
  obtain_dep ⟨L,q,oa,left,ln,res,base,ht⟩ := g.row_frame_l C hw read rp ab ob lev dn hh hn
  have proj := g.row_project_l C hw inf wm hd nd vk oa left ht reg res base
  have wf := g.image_wf_l C hw ln (cp.jensen_l Z hw ob lev) res base rfl vk nd nu prior
    us su tt ct pow ee ce num ws wk wv proj inf hd
  have xl := (g.toLr_map_d.mem_l Z hw xy ln).mpr yn
  apply wf.subgraph_l C (dj_core_ordinal_l Z κ g.limit.1) hw
  intro z w zw
  obtain ⟨zx,step⟩ := (xr.2 z w).mp zw
  exact (res.2 z w).mpr ⟨ja_value_trans_l m₀ left X xl z zx,step⟩

end YesMetaZFC.SetTheory.InnerModel
