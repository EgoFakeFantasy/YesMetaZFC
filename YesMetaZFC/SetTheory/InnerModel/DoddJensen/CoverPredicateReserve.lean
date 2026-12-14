import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed

/-! # 选壳前保留有界谓词与其支撑

先在 K 中给传递底集编号，再将关系和指标同时放入参数池。由遗漏壳定理
得到两者的原像，由临界点以下的固定性读回关系本身。调用者原有的有限
反射表和小参数集均保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ τ X D₀ t T : M.Domain} (C : M.Models ZFC)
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
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.predicate_gap_l (td : M.mem t δ)
    (seed : Dj_local_seed_d k ω t δ T) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y D₀ → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A ∧
      ∃ i R L N a H Y,
        Dj_predicate_gap_d k ω δ κ η τ j i R L N a H Y ∧ Dj_elementary_d k ω L N j := by
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  obtain_dep ⟨i,R,id',rel,cr,all⟩ := seed.predicate_l C hw cd td
  obtainₛ D₁, add := ⟪D₀ ∪ {i}⟫
  obtainₛ D₂, put := ⟪D₁ ∪ {R}⟫
  have small := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put
  obtain_dep ⟨J₀,level⟩ := ja_value_exists_l (ZF.models_kpi_l Z) R τ
  have ne : ∃ y, M.mem y J₀ :=
    ⟨δ,ja_value_ordinals_l (ZF.models_kpi_l Z) bad.ordinal level δ
      (bad.successor_below_l C hw inf hd)⟩
  obtain_dep ⟨D₃,sm,sub,chart⟩ := dj_chart_reserve_l C hw inf hd ne small
  let ψ : Lr_formula := ⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,h,cover,hit,missing⟩ :=
    bad.missing_hull_l C hw inf wm hd no sm (ψ :: Φ)
  have keep y hy := hit y (sub y ((put y).mpr (.inl hy)))
  obtain ⟨ik,rr⟩ := h.toDj_hull_map_d.fix_relation_l Z hw id' rel
    (keep i ((add i).mpr (.inr rfl))) (hit R (sub R ((put R).mpr (.inr rfl))))
  have miss : Dj_missing_d k ω κ Q A := by
    apply Classical.byContradiction
    intro none
    exact missing fun x cx loc => Classical.byContradiction fun out => none ⟨x,cx,loc,out⟩
  have card := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨L,N,a,H,Y,gap⟩ := h.toDj_lift_d.predicate_gap_l C hw rfl card hd inf
    (List.mem_cons_self ..) ik ⟨rel,cr,all⟩ rr h.square miss
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z) level gap.target
  have elem := chart.elementary_l C hw h.toDj_hull_map_d hit gap.image
    ⟨κ,ja_value_ordinals_l (ZF.models_kpi_l Z) h.height gap.source κ h.above⟩
  have old := h.toDj_lift_d.restrict_l (Ψ := Φ) (fun _ hy => List.mem_cons_of_mem _ hy)
  exact ⟨κ,η,B,j,A,Q,U,S,P,E,F,{ h with toDj_lift_d := old },cover,
    fun y hy => keep y ((add y).mpr (.inl hy)),missing,i,R,L,J₀,a,H,Y,gap,elem⟩

end YesMetaZFC.SetTheory.InnerModel
