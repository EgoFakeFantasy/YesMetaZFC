import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSmallCarrier

/-! # 小目标层派生的正列只需临界点以下的两次截断

对 δ 大小的 K 层，直接预留注入 δ 的编号，所以不再使用 δ⁺ᴷ 的原像
或它的共尾度。首漏严格低于 κ 时，仍明列最后一次截断所需的共尾度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A L N r e e' V z v : M.Domain} {Φ : List Lr_formula}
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

/-- 任意正列经 κ 和 v 两次截断的交性质。这里 v=κ 时最后一个编号
取值仍在 κ 中；v<κ 时才需 K 中的 δ=v⁺。 -/
theoremₛ Dj_lift_d.small_cc_l
    (od : M.IsOrdinal δ) (prior : Dj_prior_d k ω v A)
    (kind : v = κ ∨ (M.mem v κ ∧ ∃ a d : K.Domain,
      a.val = v ∧ d.val = δ ∧ K.IsHartogsNumber J d a))
    (wk : Lr_wide_d ω κ) (wv : Lr_wide_d ω v)
    (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N) (res : M.IsRestrictionOf I r j L)
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' N δ)
    (zd : M.mem z δ) (filter : Ed_filter_d I r z κ V) :
    Dj_cc_d ω κ V := by
  let m := g.toLr_map_d
  let d : K.Domain := ⟨δ,dj_core_ordinal_l Z δ od⟩
  obtain_dep ⟨u,nu⟩ := ZF.exists_hartogsNumber W J d
  have im := dj_core_inner_l Z ω
  have ok := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := d)).mpr od
  have du : K.mem d u := (nu.2 d ok).mpr (ZF.exists_inclusionInjection W J (fun _ t => t))
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  obtain_dep ⟨f,f',ff,cf,fi⟩ := g.index_chart_l Z hw g.move g.move du nu dt dt
  have ie := (lr_injection_l Z hw m ln g.move ee).mpr num
  have vk : M.MemberSubset v κ := kind.elim (fun eq => eq ▸ fun _ h => h)
    (fun lt => g.limit.1.transitive v lt.1)
  intro F fn
  have ft : Fn0_d ω L F := by
    apply fn.retarget_l
    intro i x ix
    obtain_dep ⟨_,y,xy,_⟩ := (filter x).mp (fn.bound_l ix).2
    exact ((res.2 x y).mp xy).1
  obtainₛ E,ef,first := ⟪e ∘ F⟫ via (fn0_function_l k ft), ie.1
  obtainₛ G,gf,next := ⟪f ∘ E⟫ via ef, fi.1
  obtain_dep ⟨c,ck,gc⟩ := wk G (fn0_of_function_l k gf)
  have cg := (fn0_of_function_l k gf).retarget_l gc
  have cc := g.fixed c ck
  have cd := od.transitive κ g.upper c ck
  have ct := lim.1.transitive _ dt _ cd
  have last_chart : ∃ h h', Rd_entry_d h h' j ∧ Dj_core_d k ω h' ∧
      M.IsSetInjectionFromTo I h c v := by
    rcases kind with eq | ⟨lt,a,b,av,bd,nb⟩
    · rw [eq]
      exact g.index_chart_l Z hw cc g.move (nu.1.transitive _ du ⟨c,d.property.transitive_l Z cd⟩ cd) nu ct dt
    · have same : b = d := Subtype.ext bd
      subst b
      rw [← av] at lt ⊢
      exact g.index_chart_l Z hw cc (g.fixed _ lt) cd nb ct
        (lim.1.transitive _ dt _ (od.transitive _ g.upper _ lt))
  obtain_dep ⟨h,h',hh,ch,hi⟩ := last_chart
  obtainₛ P,pf,last := ⟪h ∘ G⟫ via (fn0_function_l k cg), hi.1
  obtain_dep ⟨a,av,ap⟩ := wv P (fn0_of_function_l k pf)
  obtain_dep ⟨y,yk,meet⟩ := g.short_column_l Z hw prior vk av zd od
    ln cn ee ce g.move d.property ff cf cc (d.property.transitive_l Z cd) hh ch ie.2 fi.2 hi.2
  refine ⟨y,yk,?_⟩
  intro i x ix
  obtain_dep ⟨_,y',xy,zy⟩ := (filter x).mp (fn.bound_l ix).2
  obtain ⟨xl,jy⟩ := (res.2 x y').mp xy
  have iw := (fn.bound_l ix).1
  obtain_dep ⟨r',rk,xr⟩ := ie.1.2.2 x xl
  have ir := (first i r').mpr ⟨iw,x,ix,xr⟩
  obtain_dep ⟨s,_,rs⟩ := fi.1.2.2 r' rk
  have is' := (next i s).mpr ⟨iw,r',ir,rs⟩
  have sc := (cg.bound_l is').2
  obtain_dep ⟨t,_,st⟩ := hi.1.2.2 s sc
  have it := (last i t).mpr ⟨iw,s,is',st⟩
  exact meet x y' r' s t xl jy zy rk xr sc rs (((fn0_of_function_l k pf).retarget_l ap).bound_l it).2 st

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A L N r e e' v : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
local_alias "K" => dj_core_model_l Z ω
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))
include hw

/-- 只要求实际目标层 N 的注入 δ 的图属于 K 且被同一次 j 捕获。 -/
theoremₛ Dj_lift_d.small_single_l
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (od : M.IsOrdinal δ) (prior : Dj_prior_d k ω v A)
    (kind : v = κ ∨ (M.mem v κ ∧ ∃ a d : K.Domain,
      a.val = v ∧ d.val = δ ∧ K.IsHartogsNumber J d a))
    (wk : Lr_wide_d ω κ) (wv : Lr_wide_d ω v)
    (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N) (res : M.IsRestrictionOf I r j L)
    (base : Dj_frame_d k κ L δ N r)
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' N δ) :
    ∀ z, M.mem z δ → ∀ P, (∀ x, M.mem x P ↔ x = z) → Dj_long_wf_d k ω κ r P := by
  intro z zd P one
  obtain_dep ⟨V,filter⟩ := ed_filter_exists_l I Z r z κ
  apply base.singleton_wf_l C hw zd filter (dj_core_ordinal_l Z κ g.limit.1) one
  exact g.small_cc_l Z hw od prior kind wk wv ln cn res ee ce num zd filter

end YesMetaZFC.SetTheory.InnerModel
