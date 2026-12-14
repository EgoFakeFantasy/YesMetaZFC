import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCriticalLift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderEnvelope
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedReserve

/-! # 在 K 强极限目标上用可数覆盖封闭整条长超幂

原失败的 μ 与额外预约不变。若每个内部可数坐标集在 K 中有 μ 以下的
遗传小覆盖，则可将单点检验转为整个 δ 上的良基性，而不是逐层假设共同投影。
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

/-- 使用同一壳的 κ 之前的完整性以及两处共尾宽度；
只把已有的可数覆盖用于 δ 上的支撑，不预设超幂的良基性或可迭代性。 -/
theoremₛ Dj_failure_d.envelope_lift_l
    (strong : K.IsStrongLimitCardinal J d)
    (count : ∀ ⦃U⦄, M.MemberSubset U δ → M.CardinalLessOrEqual I U ω →
      ∃ V i, M.MemberSubset U V ∧ M.MemberSubset V δ ∧ M.mem i μ ∧
        Dj_small_d k ω i V ∧ Dj_hered_d k ω δ V) :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃κ η B j A Φ⦄ (_g : Dj_lift_d k ω μ δ κ τ η B j A Φ),
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Dj_prior_d k ω κ A → Lr_wide_d ω κ → (K.IsHartogsNumber J t d → Lr_wide_d ω η) →
        ∀ ⦃X r⦄, Rd_entry_d X Y j → M.IsRestrictionOf I r j X → Dj_long_wf_d k ω κ r δ := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have val := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have od : K.mem o d := Eq.mpr (congrArg (fun t => M.mem t δ) val) wd
  obtain_dep ⟨V,levV⟩ := ZF.v_exists_l J W reg.isCardinal.1
  have hh := ZFC.inaccessible_hereditary_l J cm ho od reg strong levV
  obtain_dep ⟨F,bij⟩ := ZFC.inaccessible_enumeration_l J cm ho od reg strong levV
  have tab := KP.kp_bijection_image_l l k Subtype.val im.inj im.full bij
  let y : K.Domain := ⟨Y,cy⟩
  obtainₛ P,pair := ⟪{y,F}⟫ via W
  obtain_dep ⟨R',b,N,H',cr,ob,lev,pn,dn,hn,reg'⟩ := dj_row_carrier_l C hw P.property reg.isCardinal
  have vh : V.val = H' := Z.1.eq_of_same_members V.val H' fun x => (dj_region_l Z hw hh x).trans (reg' x).symm
  subst H'
  have tr := ja_value_trans_l m₀ lev
  have yn := tr P.val pn Y ((pair y).mpr (.inl rfl))
  have fn := tr P.val pn F.val ((pair F).mpr (.inr rfl))
  obtainₛ D₁,add := ⟪D₀ ∪ {R'}⟫
  obtainₛ D₂,put := ⟪D₁ ∪ {b}⟫
  obtainₛ D₃,tag := ⟪D₂ ∪ {V.val}⟫
  obtainₛ D₄,enum := ⟪D₃ ∪ {F.val}⟫
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put) tag) enum
  have cn := cr.jensen_l Z hw ob lev
  obtain_dep ⟨D,sm,incl,post⟩ := bad.critical_lift_l C hw inf wm hd no size cn
  have keep z hz := incl z ((enum z).mpr (.inl hz))
  have keep' z hz := keep z ((tag z).mpr (.inl hz))
  have keep'' z hz := keep' z ((put z).mpr (.inl hz))
  refine ⟨D,sm,fun z hz => keep'' z ((add z).mpr (.inl hz)),?_⟩
  intro κ η B j A Φ g read hit prior wk wide X r xy xr
  obtain_dep ⟨R,rp⟩ := hit R' (keep'' R' ((add R').mpr (.inr rfl)))
  obtain_dep ⟨a,ab⟩ := hit b (keep' b ((put b).mpr (.inr rfl)))
  obtain_dep ⟨H,hv⟩ := hit V.val (keep V.val ((tag V.val).mpr (.inr rfl)))
  obtain_dep ⟨E,ef⟩ := hit F.val (incl F.val ((enum F.val).mpr (.inr rfl)))
  obtain_dep ⟨L,q,oa,left,ln,res,base,ht⟩ := g.row_frame_l C hw read rp ab ob lev dn hv hn
  have eq := (res.2 E F.val).mpr ⟨(g.toLr_map_d.mem_l Z hw ef ln).mpr fn,ef⟩
  have single := (post g read hit prior wk wide ln res).1
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed i (ik : M.mem i κ) :=
    (res.2 i i).mpr ⟨ja_value_trans_l m₀ left κ kl i ik,g.fixed i ik⟩
  have wf := base.envelope_wf_l C hw (g.pull _ _ ln cn) reg.isLimitOrdinal wd g.upper fixed hh ht eq tab single (by
    intro U sub bound
    obtain_dep ⟨A',i,ua,_,it,⟨ca,f,cf,inj⟩,he⟩ := count sub bound
    have ik := g.limit.1.transitive μ g.lower i it
    exact ⟨A',ua,⟨ca,f,cf,inj.1.mono_target_l I (g.limit.1.transitive i ik),inj.2⟩,he⟩)
  have xl := (g.toLr_map_d.mem_l Z hw xy ln).mpr yn
  apply wf.subgraph_l C (dj_core_ordinal_l Z κ g.limit.1) hw
  intro z w zw
  obtain ⟨zx,step⟩ := (xr.2 z w).mp zw
  exact (res.2 z w).mpr ⟨ja_value_trans_l m₀ left X xl z zx,step⟩

end YesMetaZFC.SetTheory.InnerModel
