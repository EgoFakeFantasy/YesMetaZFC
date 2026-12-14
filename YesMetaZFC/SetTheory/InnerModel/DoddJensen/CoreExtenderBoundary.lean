import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerSmallMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryClosed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryImage

/-! # 首次收齐低部幂集的层：逐对象的严格内部迭代窗

保留原鼠的小性、δ 站位于目标层内以及临界序列的下界。
此处不要求向外转移内模型的正则性或可迭代性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

variable (p : M.Models KP) in
set_predicate Dj_boundary_history_d / dj_boundary_history_m (δ Y y G H) in M
    using p, p.1, (kp_pair_l p) :=
  ⟪(∃ D X U α L Q V N W c R, Dj_history0_d(D,X,U,α,L,Q,G,H,V) ∧
      Dj_at_d(Q,H,V,δ,δ,N,W,c,R) ∧ N ⊆ Y ∧ y ∈ N ∧
      ∃ ν ∈ δ, Formula.satisfies_cardinalLessOrEqual_iff(X,ν)) ∧
    ∀ i ∈ δ, ∃ a ∈ δ, rd_entry0_sat_l(i,a,H) ∧ i ⊆ a⟫

variable (p : M.Models KP) in
set_predicate Dj_boundary_at_d / dj_boundary_at_m (δ Y y) in M using p :=
  ⟪∃ G H, Dj_boundary_history_d(δ,Y,y,G,H)⟫

variable (p : M.Models KP) in
set_predicate Dj_boundaries_d / dj_boundaries_m (δ Y) in M using p :=
  ⟪∀ y ∈ Y, Dj_boundary_at_d(δ,Y,y)⟫

variable {ω κ δ F P b Y V : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_low_level_d.boundaries_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (next : M.IsHartogsNumber I δ κ) (club : Oc_club_filter_d δ F)
    (big : ¬ M.CardinalLessOrEqual I P κ) (low : Dj_low_level_d k κ δ F P b Y V) : Dj_boundaries_d k δ Y := by
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have kd := (next.2 κ inf.1.1).mpr self
  have wd := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := ZFC.hartogs_regular_l I C hw inf next
  intro y yy
  obtain_dep ⟨c,cb,T,lt,yt⟩ := (ja_limit_l K low.limit low.level y).mp yy
  obtain_dep ⟨B,sv,all⟩ := low.small c cb T lt
  have out : ∃ x, M.mem x P ∧ ¬ M.mem x T := by
    apply Classical.byContradiction
    intro no
    apply big
    have pb : M.MemberSubset P B := fun x xp =>
      all x ((low.power x).mp xp).1 (Classical.byContradiction fun nt => no ⟨x,xp,nt⟩)
    obtainₛ _,inc := ⟪P ↪ B⟫ using I via pb
    obtain_dep ⟨_,f⟩ := sv
    exact ZF.exists_compositionInjection Z I inc f
  obtain_dep ⟨x,xp,nt⟩ := out
  obtain_dep ⟨xk,xlow⟩ := (low.power x).mp xp
  obtain_dep ⟨E,D,U,H,q,rank,xb,xh⟩ := (dj_lower_iff_l Z low.iterable).mp xlow
  obtain_dep ⟨theta,L,W,_,_,kl,_,step,_⟩ := dj_compare_l Z inf.1.1 q q
  have xl := (step.low_rank_l Z (.inr rfl) rank x xh).mp xb
  obtain_dep ⟨d,J,R,m,dk,xa,s,r,ks,gen⟩ :=
    (step.iterable_l Z q).ordinal_subset_mouse_l Z hw kl xl xk
  have size := gen.2.2.2.bound_l C hw inf (ZF.infinite_insert_l I Z hw inf self (a := κ)
    (fun i => (ks i).trans (or_congr_right ⟨Z.1.eq_of_same_members i κ,
      fun eq => eq ▸ fun _ => Iff.rfl⟩)))
  obtain_dep ⟨N,MV,move,_,_,a,oa,ln⟩ := m.2.1.regular_iterate_l C hw reg wd kd size club
  have xn := (move.subsets_l Z
    (fun i hi => (m.2.1.stage_l Z).ordinal.transitive κ dk i (xk i hi))).mp xa
  have ca : M.mem c a := by
    have oc := low.limit.1.mem cb
    rcases KP.ordinal_trichotomy_l k oc oa with eq | lt' | gt
    · exact (nt (ja_value_mono_l K (eq ▸ fun _ h => h) ln lt x xn)).elim
    · exact lt'
    exact (nt (ja_value_mono_l K (oc.transitive a gt) ln lt x xn)).elim
  have ab := low.strict_l C hw inf next big m.2.1 size move oa ln
  obtain_dep ⟨α,L',Q,G,H',W',d',R',_,hist,at'⟩ := move
  have h := (dj_history0_iff_l k).mp hist
  refine ⟨G,H',⟨d,J,R,α,L',Q,W',N,MV,d',R',hist,at',
    ja_value_mono_l K (low.limit.1.transitive a ab) ln low.level,
    ja_value_mono_l K (oa.transitive c ca) lt ln y yt,κ,kd,size⟩,?_⟩
  intro i id'
  have da := (h.index_domain δ).mpr ⟨δ,at'.1⟩
  obtain_dep ⟨a,ia⟩ := (h.index_domain i).mp (h.diagram.order.ordinal.transitive _ da _ id')
  exact ⟨a,h.index_lt_l Z id' ia at'.1,ia,h.index_bound_l Z m.2.1 ia⟩

end YesMetaZFC.SetTheory.InnerModel
