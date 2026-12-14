import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSmallColumn

/-! # 小目标上的全长良基性不再需要反例高度的共尾条件

在 K 中先把实际目标、Hδ 与枚举装入同一个 δ 大的传递检验层，再预约这一层
的编号。整个推导对 τ 的选择一致，不需知道 η 是否等于某个 K 后继的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ D₀ : M.Domain}
  (C : M.Models ZFC)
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

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)
variable {Y : K.Domain} (tr : K.TransitiveSet Y) (small : K.CardinalLessOrEqual J Y d)
include inf hd tr small

/-- 同一次预约可用于两种不同的首缺口。在 κ 分支只需坐标列的遗传小覆盖；
在前驱分支使用 κ 与 v 的余终宽度。两者都不用 η 的余终宽度。 -/
theoremₛ dj_small_table_l {V F : K.Domain} (hh : H_d J d V)
    (bij : K.IsSetBijectionFromTo J F d V) (extra : M.CardinalLessOrEqual I D₀ μ) :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃τ κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Lr_wide_d ω κ → ∀ ⦃X r⦄, Rd_entry_d X Y.val j → M.IsRestrictionOf I r j X →
          (Dj_prior_d k ω κ A →
            (∀ ⦃U⦄, M.MemberSubset U δ → M.CardinalLessOrEqual I U ω →
              ∃ T, M.MemberSubset U T ∧ Dj_small_d k ω κ T ∧ Dj_hered_d k ω δ T) →
            Dj_long_wf_d k ω κ r δ) ∧
          (M.mem ω μ → ∀ ⦃v : K.Domain⦄, K.IsHartogsNumber J d v → M.mem v.val κ →
            Dj_prior_d k ω v.val A → Lr_wide_d ω v.val → Dj_long_wf_d k ω κ r δ) := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have val := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have od : K.mem o d := Eq.mpr (congrArg (fun t => M.mem t δ) val) wd
  have id' : K.IsInfiniteCardinal J o d :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection W J (reg.isCardinal.1.transitive _ od)⟩
  obtain_dep ⟨R',b,N,ob,lev,yn,dn,hn,fn,E',inj⟩ :=
    dj_table_carrier_l cm ho id' od tr small (ZF.h_transitive_l J W hh) bij
  have tab := KP.kp_bijection_image_l l k Subtype.val im.inj im.full bij
  have num := KP.kp_injection_image_l l k Subtype.val im.inj im.full inj
  have ob' := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ob
  have lev' := Ja_value_d.image_l (M := K) (N := M)
    Subtype.val im.inj im.full (A := R') (a := b) (Y := N) lev
  obtainₛ D₁,add := ⟪D₀ ∪ {R'.val}⟫
  obtainₛ D₂,put := ⟪D₁ ∪ {b.val}⟫
  obtainₛ D₃,tag := ⟪D₂ ∪ {V.val}⟫
  obtainₛ D₄,enum := ⟪D₃ ∪ {F.val}⟫
  obtainₛ D,code := ⟪D₄ ∪ {E'.val}⟫
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
      (ZF.infinite_insert_l I Z hw inf extra add) put) tag) enum) code
  have keep z hz := (code z).mpr (.inl ((enum z).mpr (.inl hz)))
  have keep' z hz := keep z ((tag z).mpr (.inl hz))
  have keep'' z hz := keep' z ((put z).mpr (.inl hz))
  refine ⟨D,size,fun z hz => keep'' z ((add z).mpr (.inl hz)),?_⟩
  intro τ κ η B j A Φ g read hit wk X r xy xr
  obtain_dep ⟨R,rp⟩ := hit R'.val (keep'' R'.val ((add R'.val).mpr (.inr rfl)))
  obtain_dep ⟨a,ab⟩ := hit b.val (keep' b.val ((put b.val).mpr (.inr rfl)))
  obtain_dep ⟨H,hv⟩ := hit V.val (keep V.val ((tag V.val).mpr (.inr rfl)))
  obtain_dep ⟨G,gf⟩ := hit F.val ((code _).mpr (.inl ((enum F.val).mpr (.inr rfl))))
  obtain_dep ⟨E,ee⟩ := hit E'.val ((code _).mpr (.inr rfl))
  obtain_dep ⟨L,q,oa,left,ln,res,base,ht⟩ := g.row_frame_l C hw read rp ab ob' lev' dn hv hn
  have eq := (res.2 G F.val).mpr ⟨(g.toLr_map_d.mem_l Z hw gf ln).mpr fn,gf⟩
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed i (ik : M.mem i κ) :=
    (res.2 i i).mpr ⟨ja_value_trans_l m₀ left κ kl i ik,g.fixed i ik⟩
  have xl := (g.toLr_map_d.mem_l Z hw xy ln).mpr yn
  have core := g.pull _ _ ln N.property
  have send (wf : Dj_long_wf_d k ω κ q δ) : Dj_long_wf_d k ω κ r δ := by
    apply wf.subgraph_l C (dj_core_ordinal_l Z κ g.limit.1) hw
    intro z w zw
    obtain ⟨zx,step⟩ := (xr.2 z w).mp zw
    exact (res.2 z w).mpr ⟨ja_value_trans_l m₀ left X xl z zx,step⟩
  constructor
  · intro prior count
    have single := g.small_single_l C hw hd.1 prior (.inl rfl) wk wk ln N.property res base ee E'.property num
    exact send (base.envelope_wf_l C hw core reg.isLimitOrdinal wd g.upper fixed hh ht eq tab single count)
  · intro wm v nd vk prior wv
    have single := g.small_single_l C hw hd.1 prior (.inr ⟨vk,v,d,rfl,rfl,nd⟩) wk wv
      ln N.property res base ee E'.property num
    have proj := g.row_project_l C hw inf wm hd nd vk oa left ht (dj_region_l Z hw hh) res base
    exact send ((base.singletons_iff_l C hw core inf hd proj).mpr single)

/-- 在 δ 为 K 强极限的临界点分支，不需要另假设 Y 含有整个遗传片段。 -/
theoremₛ dj_small_envelope_l
    (strong : K.IsStrongLimitCardinal J d)
    (count : ∀ ⦃U⦄, M.MemberSubset U δ → M.CardinalLessOrEqual I U ω →
      ∃ V i, M.MemberSubset U V ∧ M.MemberSubset V δ ∧ M.mem i μ ∧
        Dj_small_d k ω i V ∧ Dj_hered_d k ω δ V)
    (extra : M.CardinalLessOrEqual I D₀ μ) :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃τ κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Dj_prior_d k ω κ A → Lr_wide_d ω κ →
        ∀ ⦃X r⦄, Rd_entry_d X Y.val j → M.IsRestrictionOf I r j X → Dj_long_wf_d k ω κ r δ := by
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
  obtain_dep ⟨D,sm,keep,post⟩ := dj_small_table_l C hw inf hd tr small hh bij extra
  refine ⟨D,sm,keep,?_⟩
  intro τ κ η B j A Φ g read hit prior wk X r xy xr
  apply (post g read hit wk xy xr).1 prior
  intro U sub bound
  obtain_dep ⟨A',i,ua,_,it,⟨ca,f,cf,inj⟩,he⟩ := count sub bound
  have ik := g.limit.1.transitive μ g.lower i it
  exact ⟨A',ua,⟨ca,f,cf,inj.1.mono_target_l I (g.limit.1.transitive i ik),inj.2⟩,he⟩

/-- 若 Y 本身包含 Hδᴷ（只要求包含，不要求为元素），可在确定首漏点
之前预约一批统一参数，随后依据实际分支调用。 -/
theoremₛ dj_small_stage_l
    (incl : ∀ x, Dj_hered_d k ω δ x → M.mem x Y.val)
    (extra : M.CardinalLessOrEqual I D₀ μ) :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃τ κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Lr_wide_d ω κ → ∀ ⦃X r⦄, Rd_entry_d X Y.val j → M.IsRestrictionOf I r j X →
          (Dj_prior_d k ω κ A →
            (∀ ⦃U⦄, M.MemberSubset U δ → M.CardinalLessOrEqual I U ω →
              ∃ T, M.MemberSubset U T ∧ Dj_small_d k ω κ T ∧ Dj_hered_d k ω δ T) →
            Dj_long_wf_d k ω κ r δ) ∧
          (M.mem ω μ → ∀ ⦃v : K.Domain⦄, K.IsHartogsNumber J d v → M.mem v.val κ →
            Dj_prior_d k ω v.val A → Lr_wide_d ω v.val → Dj_long_wf_d k ω κ r δ) := by
  have reg := dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)
  obtain_dep ⟨V,hh⟩ := ZF.h_exists_l J W reg.isCardinal
  have sub : K.MemberSubset V Y := fun x xv =>
    incl x.val ((dj_region_l Z hw hh x.val).mp xv)
  obtain_dep ⟨_,f⟩ := ZF.exists_inclusionInjection W J sub
  obtain_dep ⟨_,g⟩ := small
  have low := ZF.exists_compositionInjection W J f g
  have high := ZF.exists_inclusionInjection W J
    (show K.MemberSubset d V from fun _ h => ZF.h_ordinal_l J W reg.isLimitOrdinal hh h)
  obtain_dep ⟨F,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual W J high low
  exact dj_small_table_l C hw inf hd tr ⟨_,g⟩ hh bij extra

end YesMetaZFC.SetTheory.InnerModel
