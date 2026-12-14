import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCardinal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowLift

/-! # 首漏点等于临界序数时的交性质和首个投影障碍

以 δ⁺ᴷ 编号捕获的 K 子集，但不要求 δ 是一个 K 后继。原像上的编号
经第一次截断后，仅需两份 κ 内的图，均在同一个反射壳内取得。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A σ V T T' e e' z : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
local_alias "K" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include g hw

/-- 首漏点就是 κ 时，编号可直接压到 κ 以下。无须计算 κ 在 K 中的后继，
也不要求 δ 在 K 中为后继基数。 -/
theoremₛ Dj_lift_d.critical_cc_l {d u : K.Domain}
    (od : M.IsOrdinal δ) (eq : d.val = δ) (nu : K.IsHartogsNumber J u d)
    (prior : Dj_prior_d k ω κ A) (us : M.MemberSubset u.val τ)
    (su : Rd_entry_d σ u.val j) (tt : Rd_entry_d T T' j) (ct : Dj_core_d k ω T')
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' T' u.val)
    (ws : Lr_wide_d ω σ) (wk : Lr_wide_d ω κ)
    (zd : M.mem z δ) (pos : ∀ x, M.mem x V → ∃ y, M.mem y T' ∧ Rd_entry_d x y j ∧ M.mem z y) :
    Dj_cc_d ω κ V := by
  subst δ
  let m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have ie := (lr_injection_l Z hw m tt su ee).mpr num
  intro F fn
  have ft : Fn0_d ω T F := by
    apply fn.retarget_l
    intro i x ix
    obtain_dep ⟨y,yt,xy,_⟩ := pos x (fn.bound_l ix).2
    exact (m.mem_l Z hw xy tt).mpr yt
  obtainₛ E,ef,first := ⟪e ∘ F⟫ via (fn0_function_l k ft), ie.1
  have fe := fn0_of_function_l k ef
  obtain_dep ⟨b,bs,be⟩ := ws E fe
  have eb := fe.retarget_l be
  obtain_dep ⟨b',bb⟩ := m.value_l (m.trans σ (m.src_l su) b bs)
  have bu := (m.mem_l Z hw bb su).mp bs
  obtain_dep ⟨f,f',ff,cf,fi⟩ := g.index_chart_l Z hw bb g.move bu nu (us _ bu) dt
  have im := dj_core_inner_l Z ω
  have ok := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := d)).mpr od
  have du : K.mem d u := (nu.2 d ok).mpr (ZF.exists_inclusionInjection W J (fun _ t => t))
  obtain_dep ⟨h,h',hh,ch,hi⟩ := g.index_chart_l Z hw g.move g.move du nu dt dt
  obtainₛ G,gf,next := ⟪f ∘ E⟫ via (fn0_function_l k eb), fi.1
  obtainₛ L,lf,last := ⟪h ∘ G⟫ via gf, hi.1
  obtain_dep ⟨a,av,al⟩ := wk L (fn0_of_function_l k lf)
  obtain_dep ⟨y,yk,meet⟩ := g.short_column_l Z hw prior (fun _ t => t) av zd od
    tt ct ee ce bb (u.property.transitive_l Z bu) ff cf g.move d.property
    hh ch ie.2 fi.2 hi.2
  refine ⟨y,yk,?_⟩
  intro i x ix
  obtain_dep ⟨y',_,xy,zy⟩ := pos x (fn.bound_l ix).2
  have iw := (fn.bound_l ix).1
  have xt := (ft.bound_l ix).2
  obtain_dep ⟨r,_,xr⟩ := ie.1.2.2 x xt
  have ir := (first i r).mpr ⟨iw,x,ix,xr⟩
  have rb := (eb.bound_l ir).2
  obtain_dep ⟨s,sk,rs⟩ := fi.1.2.2 r rb
  have is' := (next i s).mpr ⟨iw,r,ir,rs⟩
  obtain_dep ⟨t,_,st⟩ := hi.1.2.2 s sk
  have it := (last i t).mpr ⟨iw,s,is',st⟩
  exact meet x y' r s t xt xy zy rb xr sk rs (((fn0_of_function_l k lf).retarget_l al).bound_l it).2 st

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A σ T T' e e' z i R L N a X Y r θ : M.Domain}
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
include inf hd

variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
local_alias "c" => (⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
include g

omit g in
private theoremₛ dj_critical_number_l {H' : M.Domain} (reg : Dj_region_d k ω δ H') :
    ∀ ⦃x y : K.Domain⦄, M.mem x.val δ → M.mem y.val δ →
      K.CardinalLessOrEqual J x y → ∃ f, M.mem f H' ∧ M.IsSetInjectionFromTo I f x.val y.val := by
  have im := dj_core_inner_l Z ω
  have lim := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
  have ld := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := d)).mpr lim
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  obtain_dep ⟨S,hs⟩ := ZF.h_exists_l J W cd
  have eq := Z.1.eq_of_same_members H' S.val fun x =>
    (reg x).trans (dj_region_l Z hw hs x).symm
  subst H'
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have val := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have wd : K.mem o d := Eq.mpr (congrArg (fun t => M.mem t δ) val)
    ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  rintro x y xd yd ⟨e,inj⟩
  obtainₛ P,prod := ⟪x ×ₖ y⟫ via l
  have ph := ZF.h_product_limit_l W ho ld wd hs
    (ZF.h_ordinal_l J W ld hs (α := x) xd) (ZF.h_ordinal_l J W ld hs (α := y) yd) prod
  have eh := ZF.h_subsets_l J W ld hs ph e fun p hp => (prod p).mpr ((fn0_of_function_l l inj.1).1 p hp)
  exact ⟨e.val,eh,KP.kp_injection_image_l l k Subtype.val im.inj im.full inj⟩

/-- 在 κ 的 K 后继以下，每个严格较小的种子都有一个单坐标投影。 -/
theoremₛ Dj_lift_d.successor_project_l {H H' : M.Domain} {b : K.Domain}
    (nb : K.IsHartogsNumber J b c)
    (oa : M.IsOrdinal a) (lev : Ja_value_d R a L) (ht : Rd_entry_d H H' r)
    (reg : Dj_region_d k ω δ H') (res : M.IsRestrictionOf I r j L)
    (base : Dj_frame_d k κ L δ N r) :
    ∀ ξ, M.mem ξ δ → M.mem ξ b.val → ∀ ζ, M.mem ζ ξ → ∃ p, Dj_proj_d κ r ξ ζ p := by
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed x (xk : M.mem x κ) :=
    (res.2 x x).mpr ⟨ja_value_trans_l m₀ lev κ kl x xk,g.fixed x xk⟩
  intro ξ xd xb ζ zx
  let x : K.Domain := ⟨ξ,dj_core_ordinal_l Z ξ (hd.1.mem xd)⟩
  have small := (nb.2 x (nb.1.mem xb)).mp xb
  exact base.project_card_l Z ht oa lev g.limit.1 g.upper fixed
    (dj_critical_number_l C hw inf hd reg (x := x) (y := c) xd g.upper small) xd zx

omit inf in
/-- Hδᴷ 不必作为元素出现在选定的原像 X 中。正列的公共点从更大的共同源层取得。 -/
theoremₛ Dj_lift_d.critical_single_l {u : K.Domain}
    (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N)
    (res : M.IsRestrictionOf I r j L) (base : Dj_frame_d k κ L δ N r)
    (nu : K.IsHartogsNumber J u d)
    (prior : Dj_prior_d k ω κ A) (us : M.MemberSubset u.val τ)
    (su : Rd_entry_d σ u.val j) (tt : Rd_entry_d T T' j) (ct : Dj_core_d k ω T')
    (pow : Dj_power_d k ω δ T')
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' T' u.val)
    (ws : Lr_wide_d ω σ) (wk : Lr_wide_d ω κ) :
    ∀ z, M.mem z δ → ∀ P, (∀ x, M.mem x P ↔ x = z) → Dj_long_wf_d k ω κ r P := by
  intro z zd P one
  obtain_dep ⟨V,filter⟩ := ed_filter_exists_l I Z r z κ
  apply base.singleton_wf_l C hw zd filter (dj_core_ordinal_l Z κ g.limit.1) one
  have m := g.toLr_map_d
  apply g.critical_cc_l Z hw hd.1 rfl nu prior us su tt ct ee ce num ws wk zd
  intro x xv
  obtain_dep ⟨xk,y,xy,zy⟩ := (filter x).mp xv
  obtain ⟨xl,jy⟩ := (res.2 x y).mp xy
  have cy := cn.transitive_l Z ((m.mem_l Z hw jy ln).mp xl)
  have sub := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1)) (by simp -implicitDefEqProofs)
    (.atom ..) ⟨Fin.cases x (fun _ => κ),fun _ => x⟩ ⟨Fin.cases y (fun _ => δ),fun _ => y⟩
    (Fin.cases jy (fun _ => g.move))
  simp only [Formula.satisfies_subset_iff] at sub
  exact ⟨y,(pow y).mpr ⟨sub.mp xk,cy⟩,jy,zy⟩

/-- 若指定图上 θ 的检验失败，必须在 θ 以内找到一个背景可数共尾的
K 基数。该点还给出严格意义的最小投影障碍，并非仅仅一个共尾序列。 -/
theoremₛ Dj_lift_d.critical_obstruction_l {H H' : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d R a L) (ht : Rd_entry_d H H' r)
    (reg : Dj_region_d k ω δ H') (res : M.IsRestrictionOf I r j L)
    (base : Dj_frame_d k κ L δ N r) (cl : Dj_core_d k ω L)
    (single : ∀ z, M.mem z δ → ∀ P, (∀ x, M.mem x P ↔ x = z) → Dj_long_wf_d k ω κ r P)
    (ot : M.IsOrdinal θ) (sub : M.MemberSubset θ δ) (bad : ¬ Dj_long_wf_d k ω κ r θ) :
    ∃ b : K.Domain, M.mem κ b.val ∧ M.mem b.val δ ∧ M.MemberSubset b.val θ ∧ K.IsCardinal J b ∧
      ¬ Lr_wide_d ω b.val ∧ (∃ S, Fn0_d ω b.val S ∧ ¬ Dj_joint_row_d κ δ r S) ∧
      ∀ x, M.mem x b.val → ∀ S, Fn0_d ω x S → Dj_joint_row_d κ δ r S := by
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have fixed x (xk : M.mem x κ) :=
    (res.2 x x).mpr ⟨ja_value_trans_l m₀ lev κ kl x xk,g.fixed x xk⟩
  apply Classical.byContradiction
  intro none
  apply bad
  apply base.joint_wf_l C hw cl single
  intro F ft
  apply Classical.byContradiction
  intro lost
  have at' : ∃ t, M.mem t δ ∧ M.MemberSubset t θ ∧ Fn0_d ω t F := by
    rcases KP.ordinal_trichotomy_l k ot hd.1 with eq | lt | gt
    · obtain rfl := eq
      obtainₛ U,ran := ⟪ranₛ(F)⟫ via fn0_function_l k ft
      have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
      have rg := ZFC.hartogs_regular_l I C hw inf hd
      obtain_dep ⟨u,ud,bound⟩ := (rg.range_bounded_of_domain_mem Z I wd (fn0_function_l k ft) ran).exists_bound
      obtain_dep ⟨t,td,ut⟩ := rg.isLimitOrdinal.2.2 u ud
      refine ⟨t,td,hd.1.transitive t td,ft.retarget_l ?_⟩
      intro i x ix
      rcases bound x ((ran x).mpr ⟨i,ix⟩) with eq | xu
      · exact eq.symm ▸ ut
      · exact (hd.1.mem td).transitive u ut x xu
    · exact ⟨θ,lt,fun _ p => p,ft⟩
    · exact (KP.mem_irrefl_d k δ (sub _ gt)).elim
  obtain_dep ⟨t,td,st,small⟩ := at'
  obtain_dep ⟨b,over,bt,rest⟩ := base.first_lost_row_l Z hw ht oa lev g.limit g.upper fixed hd.1
    (dj_critical_number_l C hw inf hd reg) td small lost
  have bd : M.mem b.val δ := by
    have im := dj_core_inner_l Z ω
    have ob := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := b)).mp rest.1.1
    rcases KP.ordinal_trichotomy_l k ob (hd.1.mem td) with eq | lt | gt
    · exact eq.symm ▸ td
    · exact hd.1.transitive t td _ lt
    · exact (KP.mem_irrefl_d k t (bt _ gt)).elim
  exact none ⟨b,over,bd,fun x xb => st x (bt x xb),rest⟩

end YesMetaZFC.SetTheory.InnerModel
