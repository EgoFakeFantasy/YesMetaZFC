import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderInternal

/-! # 只对 K 内图实施可数定向，不要求背景覆盖

若实际限制图 r 在 K 中，整张代表板已可在 K 内检验。其内部坏列落在一个
可数的 U 中。对所有这样的 U 用同一个扩大检验层编单种子，再从大图退回 r。
扩大图并不需要在 K 中。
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


/-- 把单种子良基性传至任一属于 K 的子图。 -/
theoremₛ Dj_frame_d.internal_wf_l {κ L N q H F G r : M.Domain} {d V : K.Domain}
    (s : Dj_frame_d k κ L d.val N q) (cl : Dj_core_d k ω L)
    (reg : K.IsRegularCardinal J d) (ok : M.mem ω κ) (kd : M.mem κ d.val)
    (fix : ∀ i, M.mem i κ → Rd_entry_d i i q)
    (hh : H_d J d V) (ht : Rd_entry_d H V.val q)
    (fg : Rd_entry_d F G q) (tab : M.IsSetBijectionFromTo I G d.val V.val)
    (single : ∀ z, M.mem z d.val → ∀ P, (∀ x, M.mem x P ↔ x = z) →
      Dj_long_wf_d k ω κ q P)
    (cr : Dj_core_d k ω r) (sub : ∀ ⦃x y⦄, Rd_entry_d x y r → Rd_entry_d x y q) :
    Dj_long_wf_d k ω κ r d.val := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  let a : K.Domain := ⟨κ,d.property.transitive_l Z kd⟩
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have val := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have oa : K.mem o a := Eq.mpr (congrArg (fun t => M.mem t κ) val) ok
  have od := reg.isCardinal.1.transitive a kd o oa
  apply dj_long_wf_core_l C hw ho a.property cr
  intro U ud size
  have uv := ZFC.h_small_closed_l J cm ho reg od hh
    (fun z zu => ZF.h_ordinal_l J W reg.isLimitOrdinal hh (α := z) (ud z zu)) od size
  obtain_dep ⟨f,inj⟩ := size
  obtainₛ P,prod := ⟪U ×ₖ o⟫ via l
  have pv := ZF.h_product_limit_l W ho reg.isLimitOrdinal od hh uv
    (ZF.h_ordinal_l J W reg.isLimitOrdinal hh od) prod
  have fv := ZF.h_subsets_l J W reg.isLimitOrdinal hh pv f fun p hp =>
    (prod p).mpr ((fn0_of_function_l l inj.1).1 p hp)
  obtain_dep ⟨u,un,uf⟩ := tab.2 f.val fv
  have ii := KP.kp_injection_image_l l k Subtype.val im.inj im.full inj
  obtainₛ S,one := ⟪{u}⟫
  apply Dj_long_wf_d.subgraph_l C a.property hw _ sub
  apply s.project_wf_l C hw cl (fun z zs => ((one z).mp zs).symm ▸ un) _ (single u un S one)
  intro z zu
  obtain_dep ⟨i,io,zi⟩ := ii.1.2.2 z zu
  let t : K.Domain := ⟨z,U.property.transitive_l Z zu⟩
  have ik := (reg.isCardinal.1.mem (show K.mem a d from kd)).transitive o oa
    ⟨i,o.property.transitive_l Z io⟩ io
  obtain_dep ⟨p,pr⟩ := s.envelope_project_l Z ht fg tab.1.1 (fix i ik) uf ii
    (show M.mem z d.val from ud t zu) zi
  exact ⟨u,p,(one _).mpr rfl,pr⟩

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)
variable {Y : K.Domain} (tr : K.TransitiveSet Y) (small : K.CardinalLessOrEqual J Y d)
include inf hd tr small

/-- 先预约小检验层，再取同一次壳。在 κ 以下无遗漏时，对任一
属于 K 的实际限制图，毋须假定 η 宽、可数覆盖或 μ 大于 ω₁。 -/
theoremₛ dj_internal_stage_l
    (incl : ∀ x, Dj_hered_d k ω δ x → M.mem x Y.val)
    (extra : M.CardinalLessOrEqual I D₀ μ) :
    ∃ D, M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃τ κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        Dj_prior_d k ω κ A → Lr_wide_d ω κ → ∀ ⦃X r⦄, Rd_entry_d X Y.val j → M.IsRestrictionOf I r j X →
          Dj_core_d k ω r → Dj_long_wf_d k ω κ r δ := by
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
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have val := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have od : K.mem o d := Eq.mpr (congrArg (fun t => M.mem t δ) val) wd
  have id' : K.IsInfiniteCardinal J o d :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection W J (reg.isCardinal.1.transitive _ od)⟩
  obtain_dep ⟨R',b,N,ob,lev,yn,dn,hn,fn,E',inj⟩ :=
    dj_table_carrier_l cm ho id' od tr ⟨_,g⟩ (ZF.h_transitive_l J W hh) bij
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
  intro τ κ η B j A Φ h read hit prior wk X r xy xr cr
  obtain_dep ⟨R,rp⟩ := hit R'.val (keep'' R'.val ((add R'.val).mpr (.inr rfl)))
  obtain_dep ⟨a,ab⟩ := hit b.val (keep' b.val ((put b.val).mpr (.inr rfl)))
  obtain_dep ⟨H,hv⟩ := hit V.val (keep V.val ((tag V.val).mpr (.inr rfl)))
  obtain_dep ⟨G,gf⟩ := hit F.val ((code _).mpr (.inl ((enum F.val).mpr (.inr rfl))))
  obtain_dep ⟨E,ee⟩ := hit E'.val ((code _).mpr (.inr rfl))
  obtain_dep ⟨L,q,oa,left,ln,res,base,ht⟩ := h.row_frame_l C hw read rp ab ob' lev' dn hv hn
  have eq := (res.2 G F.val).mpr ⟨(h.toLr_map_d.mem_l Z hw gf ln).mpr fn,gf⟩
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed i (ik : M.mem i κ) :=
    (res.2 i i).mpr ⟨ja_value_trans_l m₀ left κ kl i ik,h.fixed i ik⟩
  have xl := (h.toLr_map_d.mem_l Z hw xy ln).mpr yn
  have core := h.pull _ _ ln N.property
  have single := h.small_single_l C hw hd.1 prior (.inl rfl) wk wk ln N.property res base ee E'.property num
  have ok : M.mem ω κ :=
    ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
      (fun eq' => eq'.symm ▸ h.lower) (h.limit.1.transitive μ h.lower ω)
  apply base.internal_wf_l C hw core reg ok h.upper fixed hh ht eq tab single cr
  intro z w zw
  obtain ⟨zx,step⟩ := (xr.2 z w).mp zw
  exact (res.2 z w).mpr ⟨ja_value_trans_l m₀ left X xl z zx,step⟩

end YesMetaZFC.SetTheory.InnerModel
