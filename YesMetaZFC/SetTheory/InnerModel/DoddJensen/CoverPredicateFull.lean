import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCeiling

/-! # K 后继处完整遗传片段的全部参数同像

对整个 Hᵏ(δ⁺)，每个点在片段内有可单射进 δ 的传递容器。
壳图只需有界反射；第一缺口的前驱不必等于小片段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ η R L N B j A a X Y T m x : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable {t d : D.Domain} (next : D.IsHartogsNumber J t d) (dd : d.val = δ)
  (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (ln : Rd_entry_d L N j) (reg : Dj_region_d k ω t.val N)
include hw next dd g reg

private theoremₛ dj_top_number_l (xn : M.mem x N) :
    ∃ U f, M.mem U N ∧ M.mem f N ∧ M.TransitiveSet U ∧ M.mem x U ∧ M.IsSetInjectionFromTo I f U δ := by
  subst δ
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have kt := lim.1.transitive _ dt κ g.upper
  have wt := ordinal_down_l k (hw.isOrdinal k) lim.1 (hw.subset_limitOrdinal k g.limit) kt
  have im := dj_core_inner_l Z ω
  obtainₛ o,ho := ⟪ωₛ[D]⟫ via W
  have wo := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun z => M.mem z t.val) wo) wt
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  have raw := dj_region_l Z hw hh
  have eq := Z.1.eq_of_same_members N H.val fun z => (reg z).trans (raw z).symm
  rw [eq] at xn ⊢
  let y : D.Domain := ⟨x,H.property.transitive_l Z xn⟩
  obtain_dep ⟨U,u,tc,ut,f,inj⟩ := (hh y).mp xn
  obtain_dep ⟨_,num⟩ := (next.2 u (next.1.mem ut)).mp ut
  obtain_dep ⟨q,qu⟩ := ZF.exists_compositionInjection W J inj num
  have uh := (hh U).mpr (ZF.hmem_of_subset_l J W lt tc.1 (D := U) (fun _ h => h) ut ⟨f,inj⟩)
  obtainₛ P,prod := ⟪U ×ₖ d⟫ via l
  have ph := ZF.h_product_limit_l W ho lt ot hh uh (ZF.h_ordinal_l J W lt hh (α := d) dt) prod
  have qh := ZF.h_subsets_l J W lt hh ph q (fun p hp => (prod p).mpr ((fn0_of_function_l l qu.1).1 p hp))
  exact ⟨U.val,q.val,uh,qh,image_transitive_l (M := D) (N := M) Subtype.val im.full tc.1,
    tc.2.1,KP.kp_injection_image_l l k Subtype.val im.inj im.full qu⟩

private set_predicate Dj_top_container_d / dj_top_container_m (κ L x) in M using Z.1 :=
  ⟪∃ U ∈ L, ∃ f ∈ L, Formula.satisfies_isTransitive_iff(U) ∧ x ∈ U ∧ co_inj0_sat_l(U,κ,f)⟫

include ln

theoremₛ Dj_lift_d.top_container_l (xl : M.mem x L) :
    ∃ U f, M.mem U L ∧ M.mem f L ∧ M.TransitiveSet U ∧ M.mem x U ∧ M.IsSetInjectionFromTo I f U κ := by
  let l' := g.toLr_map_d
  obtain_dep ⟨y,xy⟩ := l'.value_l (l'.trans L (l'.src_l ln) x xl)
  obtain_dep ⟨U,f,un,fn,tu,yu,inj⟩ :=
    dj_top_number_l Z hw next dd g reg ((l'.mem_l Z hw xy ln).mp xl)
  let φ := dj_top_container_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let ρ (b c v : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases c (fun _ => v)),fun _ => b⟩
  have sat b c v : Formula.satisfies (ρ b c v) φ ↔ Dj_top_container_d b c v := dj_top_container_sat_l Z ..
  have eq := l'.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.existsMem _ (.existsMem _ (.conj (Formula.isTransitive_delta0 _)
      (.conj (.mem ..) (co_inj0_delta_l ..)))))
    (ρ κ L x) (ρ δ N y) (Fin.cases g.move (Fin.cases ln (fun _ => xy)))
  obtain_dep ⟨U',ul,h,hl,tu',xu,hi⟩ := (sat κ L x).mp
    (eq.mpr ((sat δ N y).mpr ⟨U,un,f,fn,tu,yu,(co_inj0_iff_l k).mpr inj⟩))
  exact ⟨U',h,ul,hl,tu',xu,(co_inj0_iff_l k).mp hi⟩

variable (gap : Ra_first_gap_d R η L a X Y) (sub : M.MemberSubset L X)
include gap sub

theoremₛ Dj_lift_d.top_rows_l (height : Ra_height_d η L) :
    ∀ b, M.mem b η → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f b κ := by
  intro b be
  have bl := ((height b).mp be).1
  obtain_dep ⟨_,_,_,fl,tu,bu,inj⟩ := g.top_container_l Z hw next dd ln reg bl
  exact ja_restrict_injection_l Z gap.ordinal gap.level (sub _ fl) (sub _ bl)
    (sub _ ((height κ).mp g.above).1) inj (tu _ bu)

/-- 不只是在所有的有界子集和序数上同像。此处 L 无须已被识别为某相对层。 -/
theoremₛ Dj_lift_d.top_image_l (cn : Dj_core_d k ω N) (s : Dj_bounded_map_d X T m)
    (agree : ∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) :
    ∀ u v, M.mem u L → Rd_entry_d u v j → Rd_entry_d u v m := by
  intro u v ul uv
  obtain_dep ⟨U,_,ul',fl,tu,uu,inj⟩ := g.top_container_l Z hw next dd ln reg ul
  obtain_dep ⟨_,_,_,_,same⟩ := g.numbered_image_l Z hw (next.isCardinal W J)
    gap ln cn s agree tu (sub _ ul') (sub _ fl) inj
  exact same u v uu uv

end YesMetaZFC.SetTheory.InnerModel
