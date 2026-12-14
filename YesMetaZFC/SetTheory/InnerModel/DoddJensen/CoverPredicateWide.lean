import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReservoir
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateProjection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowReserve

/-! # 小种子首缺口的同壳长扩张

先预留 K 的 δ 幂集和编号，再取包含原反例的同一遗漏壳。在 δ 为 K 后继、
前驱 v 和必要的最高编号域足够宽的分支，无需额外的良基性、迭代性或完整
原像假设。宽度条件仅用于最后的可数交步骤，不影响首漏和投影的选取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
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

local_alias "J" => kp_pair_l l
local_alias "τ₀" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.predicate_reservoir_l (td : M.mem t δ)
    (seed : Dj_local_seed_d k ω t δ T) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y D₀ → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A ∧
      ∃ i R L N a H Y r, Dj_predicate_gap_d k ω δ κ η τ j i R L N a H Y ∧
        Dj_elementary_d k ω L N j ∧ M.mem η a ∧ M.mem L H ∧
        M.IsRestrictionOf I r j L ∧ Dj_frame_d k κ L δ N r ∧ Dj_directed_d κ δ r ∧
        ∀ ⦃v : D.Domain⦄, M.mem ω v.val → M.mem v.val κ → D.IsHartogsNumber J d v →
          Dj_prior_d k ω v.val A →
          (∀ ξ, M.mem ξ δ → ∀ ζ, M.mem ζ ξ → ∃ p, Dj_proj_d κ r ξ ζ p) ∧
          (Lr_wide_d ω v.val → (D.IsHartogsNumber J τ₀ d → Lr_wide_d ω η) →
           Dj_long_wf_d k ω κ r δ ∧
           ∃ G V W' m, Dj_pool_d H κ H G ∧ Dj_real_d k κ L δ δ N r H G V W' ∧
             Dj_choice_d κ L G ∧ Dj_principal_d κ δ H G V W' m ∧ Dj_bounded_map_d H V m ∧
             Ra_cofinal_d V m ∧ Dj_frame_d k κ H δ V m ∧ Rd_entry_d R R m ∧
             (∀ y, M.mem y V → Ra_bounded_d δ y → M.mem y N) ∧
             (∀ x y, M.mem x H → Ra_bounded_d κ x → Rd_entry_d x y j → Rd_entry_d x y m)) := by
  obtain_dep ⟨u,T',e',D₁,nu,us,pow,ct,ce,num,sm,sub,rows⟩ :=
    bad.row_reserve_l C hw inf wm hd no extra
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,h,cover,hit,miss,i,R,L,N,a,H,Y,s,elem⟩ :=
    bad.predicate_gap_l C hw inf wm hd no sm td seed Φ
  have g := h.toDj_lift_d
  have ea := s.above_hull_l C hw (bad.cardinal_l Z hw inf.1.1) g (fun _ q => q)
    s.gap (g.toLr_map_d.src_l g.image) g.height
  have lh := ja_value_mem_l (ZF.models_kpi_l Z) ea s.source s.gap.level
  obtain_dep ⟨r,res,base,dir⟩ := s.frame_l C hw g elem
  refine ⟨κ,η,B,j,A,Q,U,S,P,E,F,h,cover,fun y hy => hit y (sub y hy),miss,
    i,R,L,N,a,H,Y,r,s,elem,ea,lh,res,base,dir,?_⟩
  intro v wv vk nd prior
  have proj ξ (xd : M.mem ξ δ) ζ (zx : M.mem ζ ξ) :=
    s.project_l C hw g res base wv vk nd rfl inf hd xd zx
  refine ⟨proj,?_⟩
  intro wide higher
  obtain_dep ⟨σ,T₀,e,su,tt,ee,cof⟩ := rows g hit
  have ws : Lr_wide_d ω σ := by
    rcases cof with ⟨rfl,ut⟩ | ok
    · have same : u = τ₀ := Subtype.ext ut
      exact higher (same ▸ nu)
    · exact ok
  have cn := s.pred.2.1.jensen_l Z hw bad.ordinal s.target
  have wf := g.image_wf_l C hw s.image cn res base rfl vk nd nu prior us su tt ct pow ee ce num
    ws h.wide wide proj inf hd
  exact ⟨wf,s.reservoir_l C hw g res base wf hd.1⟩

end YesMetaZFC.SetTheory.InnerModel
