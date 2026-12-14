import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderSample
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderProjection

/-! # 由实际编号表排除任意高 K 代表的下降

v<κ，δ=v⁺ᴷ，u=δ⁺ᴷ。对原壳确实捕获的 K 幂集与编号，
逐个种子证明正列的可数交，再用一坐标投影实现全长良基性。
这里没有预设任何超幂良基，也不要求源层含 κ 上所有 K 的关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A σ T T' e e' z i R L N a X Y r : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N)
  (res : M.IsRestrictionOf I r j L) (base : Dj_frame_d k κ L δ N r)
  {v d u : K.Domain} (eq : d.val = δ) (vk : M.mem v.val κ)
  (nd : K.IsHartogsNumber J d v) (nu : K.IsHartogsNumber J u d)
  (prior : Dj_prior_d k ω v.val A) (us : M.MemberSubset u.val τ)
  (su : Rd_entry_d σ u.val j) (tt : Rd_entry_d T T' j) (ct : Dj_core_d k ω T')
  (pow : Dj_power_d k ω δ T')
  (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' T' u.val)
  (ws : Lr_wide_d ω σ) (wk : Lr_wide_d ω κ) (wv : Lr_wide_d ω v.val)
include hw g ln cn res eq vk nd nu prior us su tt ct pow ee ce num ws wk wv

/-- 适用于 j 的任何同域限制，不联立不同迭代映射。 -/
theoremₛ Dj_lift_d.image_cc_l {V} (od : M.IsOrdinal δ)
    (zd : M.mem z δ) (filter : Ed_filter_d I r z κ V) : Dj_cc_d ω κ V := by
  have m := g.toLr_map_d
  apply g.index_cc_l Z hw od eq vk nd nu prior us su tt ct ee ce num ws wk wv zd
  intro x xv
  obtain_dep ⟨xk,y,xy,zy⟩ := (filter x).mp xv
  obtain ⟨xl,jy⟩ := (res.2 x y).mp xy
  have cy := cn.transitive_l Z ((m.mem_l Z hw jy ln).mp xl)
  have sub := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1)) (by simp -implicitDefEqProofs)
    (.atom ..) ⟨Fin.cases x (fun _ => κ),fun _ => x⟩ ⟨Fin.cases y (fun _ => δ),fun _ => y⟩
    (Fin.cases jy (fun _ => g.move))
  simp only [Formula.satisfies_subset_iff] at sub
  exact ⟨y,(pow y).mpr ⟨sub.mp xk,cy⟩,jy,zy⟩

include base in
theoremₛ Dj_lift_d.image_wf_l
    (proj : ∀ ξ, M.mem ξ δ → ∀ ζ, M.mem ζ ξ → ∃ p, Dj_proj_d κ r ξ ζ p)
    (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ) :
    Dj_long_wf_d k ω κ r δ := by
  apply (base.singletons_iff_l C hw (g.pull _ _ ln cn) inf hd proj).mpr
  intro x xd P one
  obtain_dep ⟨V,filter⟩ := ed_filter_exists_l I Z r x κ
  have cc := g.image_cc_l C hw ln cn res eq vk nd nu prior us su tt ct pow ee ce num ws wk wv hd.1 xd filter
  exact base.singleton_wf_l C hw xd filter (dj_core_ordinal_l Z κ g.limit.1) one cc

end YesMetaZFC.SetTheory.InnerModel
