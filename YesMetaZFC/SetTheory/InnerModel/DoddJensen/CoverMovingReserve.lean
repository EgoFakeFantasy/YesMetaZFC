import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingGap

/-! # 同一遗漏壳中的两份种子

大种子在 K 内提供 δ 上的关系 S，Jτ[S] 含 Hᴷ(δ⁺)。另保留小种子
及其支撑，从固定参数读回 S 的原像 R 在 κ 上生成全部 Hᴷ(δ)。
θ=δ⁺ 在 K 内计算；δ 与 μ 的后继关系则在 M 内计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ τ X D₀ t T T₁ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I D₀ μ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
local_alias "J" => kp_pair_l l
local_alias "τ₀" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.double_seed_l (td : M.mem t δ)
    (seed : Dj_local_seed_d k ω t δ T) {c : D.Domain} (next : D.IsHartogsNumber J c d)
    (big : Dj_local_seed_d k ω δ c.val T₁) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S₀ P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S₀ P E F Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y D₀ → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A ∧
      ∃ R S L N a H Y, Dj_moving_gap_d k ω δ κ η τ c.val j R S L N a H Y ∧
        Dj_elementary_d k ω L N j ∧
        (∀ x, Dj_hered_d k ω c.val x → M.mem x N) ∧
        (c.val = τ → E = L ∧ F = N ∧ Dj_region_d k ω τ N) := by
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have dc : M.mem δ c.val := (next.2 d cd.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have ct := bad.cardinal_l Z hw inf.1.1
  have dt := bad.successor_below_l C hw inf hd
  have cap : M.MemberSubset c.val τ := by
    rcases KP.ordinal_trichotomy_l l next.1 ct.1 with eq | lt | gt
    · exact (show c.val = τ from congrArg Subtype.val eq) ▸ fun _ h => h
    · exact bad.ordinal.transitive _ lt
    · exact (ZF.cardinal_not_le_member_l J W ct (μ := d) dt ((next.2 τ₀ ct.1).mp gt)).elim
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have wt := bad.ordinal.transitive δ dt ω wd
  obtain_dep ⟨S,upper⟩ := big.supported_predicate_l C hw cd
  obtain_dep ⟨N,level⟩ := ja_value_exists_l (ZF.models_kpi_l Z) S τ
  have ne : ∃ y, M.mem y N := ⟨δ,ja_value_ordinals_l (ZF.models_kpi_l Z) bad.ordinal level δ dt⟩
  have land (x) (hx : Dj_hered_d k ω c.val x) : M.mem x N := by
    apply (upper.2.1.predicate_part_l C hw wt ct dt level upper.1 x).mpr
    refine ⟨?_,upper.2.2 x hx⟩
    obtain_dep ⟨Y,i,ic,h⟩ := hx
    exact ⟨Y,i,cap i ic,h⟩
  obtainₛ D₁, add := ⟪D₀ ∪ {t}⟫
  obtainₛ D₂, put := ⟪D₁ ∪ {T}⟫
  obtainₛ D₃, tag := ⟪D₂ ∪ {S}⟫
  have small := ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put) tag
  obtain_dep ⟨D₄,sm,sub,chart⟩ := dj_chart_reserve_l C hw inf hd ne small
  let ψ : Lr_formula := ⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,U,S₀,P,E,F,h,cover,hit,missing⟩ :=
    bad.missing_hull_l C hw inf wm hd no sm (ψ :: Φ)
  have keep y hy := hit y (sub y ((tag y).mpr (.inl hy)))
  have take y hy := keep y ((put y).mpr (.inl hy))
  obtain_dep ⟨R,rs⟩ := hit S (sub S ((tag S).mpr (.inr rfl)))
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Z) R η
  obtain_dep ⟨V,lv,vτ⟩ := lr_moving_map_l Z hw (List.mem_cons_self ..) rs h.toLr_map_d h.image ll
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z) level vτ
  have oc := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp next.1
  have pred := h.toDj_hull_map_d.pull_predicate_l C hw hd td seed
    (take t ((add t).mpr (.inr rfl))) (keep T ((put T).mpr (.inr rfl)))
    rs upper.1 upper.2.1 lv h.height ll (by
      intro x hx
      obtain_dep ⟨Y,i,id',rest⟩ := hx
      exact land x ⟨Y,i,oc.transitive _ dc i id',rest⟩)
  have miss : Dj_missing_d k ω κ Q A := by
    apply Classical.byContradiction
    intro none
    exact missing fun x cx loc => Classical.byContradiction fun out => none ⟨x,cx,loc,out⟩
  obtain_dep ⟨a,H,Y,gap⟩ := h.toDj_lift_d.moving_gap_l C hw rfl ct hd inf
    (List.mem_cons_self ..) pred upper rs ll vτ lv h.square miss
  have elem := chart.elementary_l C hw h.toDj_hull_map_d hit gap.image
    ⟨κ,ja_value_ordinals_l (ZF.models_kpi_l Z) h.height gap.source κ h.above⟩
  have old := h.toDj_lift_d.restrict_l (Ψ := Φ) (fun _ hy => List.mem_cons_of_mem _ hy)
  refine ⟨κ,η,B,j,A,Q,U,S₀,P,E,F,{ h with toDj_lift_d := old },cover,
    fun y hy => take y ((add y).mpr (.inl hy)),missing,R,S,L,N,a,H,Y,gap,elem,land,?_⟩
  intro eq
  have reg := upper.level_l C hw wt ct dt vτ (show M.MemberSubset τ c.val from eq ▸ fun _ h => h)
  have same := Z.1.eq_of_same_members F N fun x => (h.targetPart x).trans (reg x).symm
  exact ⟨h.toLr_map_d.inj_l (same ▸ h.part) lv,same,reg⟩

end YesMetaZFC.SetTheory.InnerModel
