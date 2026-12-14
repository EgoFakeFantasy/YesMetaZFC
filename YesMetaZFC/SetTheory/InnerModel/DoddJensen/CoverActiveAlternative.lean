import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveBoundary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveReserve

/-! # 共站模型上的实际二择一

同一次迭代的主值与活跃测度均由参数类计算。若首次投影过低，给出
Jδ[R] 中真实的 κ 子集；否则直接构造 Σ₁ 长幂、其测度与双向临界界。
不将返回的子集断言为已越过更短的预留层，也不假定常值像共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω R μ κ X U i Y V D L A B j r : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "P" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))
variable {t : P.Domain}
local_alias "δ" => t.val

theoremₛ Dj_core_d.iterate_power_l
    (cr : Dj_core_d k ω R) (ct : P.IsCardinal J t) (wt : M.mem ω δ)
    (rel : M.IsSetRelationOn I R κ) (lev : Ja_value_d R δ D)
    (ix : Ja_member_d R X) (iu : Ja_member_d R U) (it : Dj_iterable_d k κ X U)
    (iter : Dj_iterate_d k κ X U i δ Y V)
    (reg : M.IsRegularCardinal I δ) (ld : M.IsLimitOrdinal δ)
    (club : Oc_club_filter_d δ L) (cut : Ra_cut_d L Y V)
    (same : ∀ z, Ra_bounded_d κ z → (M.mem z Y ↔ M.mem z X))
    (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_boundary_tests → p ∈ Φ)
    (xa : Rd_entry_d X A j) (res : M.IsRestrictionOf I r j X)
    (windows : Dj_boundaries_d k δ A) (host : Dj_host_d δ A)
    (s : Dj_frame_d k κ X δ A r) (wf : Dj_long_wf_d k ω κ r δ) :
    (∃ z, M.mem z D ∧ M.MemberSubset z κ ∧ ¬ M.mem z Y ∧ ¬ M.mem z X) ∨
    ∃ c E, ∃ src : Spred_d I c Y V E, ∃ β T m d S b W, ∃ dst : Spred_d I b T S W,
      Ra_pr1_d k ω c Y β ∧ M.mem κ β ∧
      Dj_bounded_map_d Y T m ∧ Dj_frame_d k κ Y δ T m ∧ Rd_entry_d δ d m ∧ M.mem δ d ∧
      (∀ u v, M.mem u Y → Ra_bounded_d κ u → Rd_entry_d u v r → Rd_entry_d u v m) ∧
      Dj_stage_d d T S ∧ Dj_cc_d ω d S ∧ Dj_iterable_d k d T S ∧
      Spred_s1map_d I c E b W m src.1 dst.1 ∧ Dj_table_push_d k src dst m ∧
      (∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u A) ∧
        ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X := by
  have st := iter.stage_l
  obtain_dep ⟨a,oa,ly⟩ := st.level
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨c,E,src⟩ := spred_exists_l I Z ⟨δ,st.index⟩ (show M.MemberSubset V Y from fun _ h => (cut.1 _ h).1)
  obtain_dep ⟨β,proj,_⟩ := ra_pr1_exists_l Z hw src ty
  have low z zy b := (same z b).mp zy
  have back z zx b := (same z b).mpr zx
  rcases cr.iterate_projectum_l C hw ct wt g.upper rel lev ix iu it iter src proj
    (fun z zx b => back z zx (.inl b)) with kb|miss
  · have core {z} (zr : Ja_member_d R z) : Dj_core_d k ω z := by
      obtain_dep ⟨α,H,oh,lh,zh⟩ := zr
      exact (cr.jensen_l Z hw oh lh).transitive_l Z zh
    obtain ⟨_,yr,vr⟩ := iter.in_predicate_l Z ix iu it
    obtain_dep ⟨G,T,F,m,d,S,b,W,dst,_,tab,h,f,dd,up,agree,_,stage,cc,iterable,elem,push⟩ :=
      proj.active_mouse_l C hw st wt reg club (fun _ x => (cut.1 _ x).2) src
        kb g.limit low back s g.upper ld wf (core yr) (core vr)
    have base : Dj_host_d κ Y := ⟨ty _ st.index _ g.upper,V,a,oa,ly⟩
    have target : Dj_host_d δ T :=
      ⟨(h.graph.bound_l f.move).2,S,stage.level⟩
    exact .inr ⟨c,E,src,β,T,m,d,S,b,W,dst,proj,kb,h,f,dd,up,agree,stage,cc,iterable,elem,push,
      tab.active_bounded_l Z hw g.limit hd.1 base target host low agree,
      tab.active_boundary_l C hw inf hd g read xa res windows base target low agree⟩
  exact .inl miss

end YesMetaZFC.SetTheory.InnerModel
