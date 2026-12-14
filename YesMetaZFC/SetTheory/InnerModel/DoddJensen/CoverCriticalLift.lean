import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCriticalRow

/-! # 首漏在 κ 时，预留同一张图上的长检验

若 χ=δ⁺ᴷ<τ，编号上界在选壳时自动具有所需的宽度。若二者相等则
仍须给 η 的宽度。结论作用于指定 K 目标 Y 的实际原像，不把 δ 当成 κ⁺ᴷ。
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

variable {D₀ W₀ : M.Domain} (bad : Dj_failure_d k ω μ τ W₀)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I D₀ μ) (cy : Dj_core_d k ω Y)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : K.Domain)
include bad no extra cy

/-- 以一次预约同时控制所有小于 κ⁺ᴷ 的序数段；超过这一界后，只有
背景可数共尾的 K 基数可能阻断投影。q 是同一 j 在较大检验层中的限制。 -/
theoremₛ Dj_failure_d.critical_lift_l :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃κ η B j A Φ⦄ (g : Dj_lift_d k ω μ δ κ τ η B j A Φ),
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Dj_prior_d k ω κ A → Lr_wide_d ω κ → (K.IsHartogsNumber J t d → Lr_wide_d ω η) →
        ∀ ⦃X r⦄, Rd_entry_d X Y j → M.IsRestrictionOf I r j X →
          (∀ u, M.mem u δ → ∀ P, (∀ x, M.mem x P ↔ x = u) → Dj_long_wf_d k ω κ r P) ∧
          (∀ ⦃b : K.Domain⦄, K.IsHartogsNumber J b ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ →
            ∀ θ, M.mem θ b.val → M.mem θ δ → Dj_long_wf_d k ω κ r θ) ∧
          ∃ q, (∀ ⦃x y⦄, Rd_entry_d x y r → Rd_entry_d x y q) ∧
            ∀ θ, M.IsOrdinal θ → M.MemberSubset θ δ → ¬ Dj_long_wf_d k ω κ r θ →
              ∃ b : K.Domain, M.mem κ b.val ∧ M.mem b.val δ ∧ M.MemberSubset b.val θ ∧ K.IsCardinal J b ∧
                ¬ Lr_wide_d ω b.val ∧ (∃ S, Fn0_d ω b.val S ∧ ¬ Dj_joint_row_d κ δ q S) ∧
                ∀ x, M.mem x b.val → ∀ S, Fn0_d ω x S → Dj_joint_row_d κ δ q S := by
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
  intro κ η B j A Φ g read hit prior wk wide X r xy xr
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
  have cn := cp.jensen_l Z hw ob lev
  have cl := g.pull _ _ ln cn
  have cx := dj_core_ordinal_l Z (ω := ω) κ g.limit.1
  have xl := (g.toLr_map_d.mem_l Z hw xy ln).mpr yn
  have subgraph : ∀ ⦃z w⦄, Rd_entry_d z w r → Rd_entry_d z w q := by
    intro z w zw
    obtain ⟨zx,step⟩ := (xr.2 z w).mp zw
    exact (res.2 z w).mpr ⟨ja_value_trans_l m₀ left X xl z zx,step⟩
  have single := g.critical_single_l C hw hd ln cn res base nu prior us su tt ct pow ee ce num ws wk
  refine ⟨fun z zd P one => (single z zd P one).subgraph_l C cx hw subgraph,?_,q,subgraph,?_⟩
  · intro h nh θ th td
    have proj := g.successor_project_l C hw inf hd nh oa left ht reg res base
    obtainₛ P,one := ⟪{θ}⟫
    apply Dj_long_wf_d.subgraph_l C cx hw _ subgraph
    apply base.project_wf_l C hw cl (fun z zp => ((one z).mp zp).symm ▸ td) _ (single θ td P one)
    intro z zt
    obtain_dep ⟨p,pr⟩ := proj θ td th z zt
    exact ⟨θ,p,(one θ).mpr rfl,pr⟩
  · intro θ ot td lost
    exact g.critical_obstruction_l C hw inf hd oa left ht reg res base cl single ot td
      (fun wf => lost (wf.subgraph_l C cx hw subgraph))

end YesMetaZFC.SetTheory.InnerModel
