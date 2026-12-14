import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCoordinates
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirLanding
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 首漏前驱的真实长超幂与有界谓词

Dodd–Jensen §4。只把 K 的 κ² 测试反射到原像，不把整个前驱放进原像。
所有的 δ 坐标同时坍塌。保留向后的 κ² 一致性和向前的 δ² 落点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η i R L N B j A a X Y b U r x z D : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
variable {τ : M.Domain} (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (s : Dj_predicate_gap_d k ω δ κ η τ j i R L N a X Y)
include hw g s

/-- 壳所保留的完整初等图给出全部 δ 坐标及公共投影。 -/
theoremₛ Dj_predicate_gap_d.frame_l (elem : Dj_elementary_d k ω L N j) :
    ∃ r, M.IsRestrictionOf I r j L ∧ Dj_frame_d k κ L δ N r ∧ Dj_directed_d κ δ r := by
  obtain_dep ⟨c,P,d,Q,r,sl,sn,res,map⟩ := elem
  have kl := ja_value_ordinals_l K g.height s.source κ g.above
  have lt := ja_value_trans_l K s.source
  have nt := ja_value_trans_l K s.target
  have base : Dj_frame_d k κ L δ N r := by
    refine ⟨(res.2 κ δ).mpr ⟨kl,g.move⟩,map.1,(ja_value_closed_l K g.height s.source).1,?_,
      fun _ h => ja_separation_l Z g.height s.source h,
      fun φ ρ => ja_uniform_l Z g.height s.source kl kl φ ρ⟩
    intro n φ dp cp
    exact smap_delta_l I Z hw lt nt sl sn map φ cp dp
  obtain_dep ⟨p,q,pl,ql,fp,fq,hit⟩ := ja_coordinates_l Z hw g.height s.source g.limit kl
  exact ⟨r,res,base,fun _ _ => base.combine_l Z pl ql fp fq hit⟩

/-- 由首缺口的 old 字段实际取得长超幂的全部测试；原谓词 R 被常值图固定。 -/
theoremₛ Dj_predicate_gap_d.reservoir_l
    (res : M.IsRestrictionOf I r j L) (base : Dj_frame_d k κ L δ N r)
    (wf : Dj_long_wf_d k ω κ r δ) (od : M.IsOrdinal δ) :
    ∃ G T F m, Dj_pool_d X κ X G ∧ Dj_real_d k κ L δ δ N r X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m ∧
      Ra_cofinal_d T m ∧ Dj_frame_d k κ X δ T m ∧ Rd_entry_d R R m ∧
      (∀ y, M.mem y T → Ra_bounded_d δ y → M.mem y N) ∧
      (∀ x y, M.mem x X → Ra_bounded_d κ x → Rd_entry_d x y j → Rd_entry_d x y m) := by
  have kl := base.inject.1.input_mem_of_pairMember base.move
  have incl := ja_value_mono_l K s.gap.above s.source s.gap.level
  have host : Dj_host_d κ X := ⟨incl κ kl,R,a,s.gap.ordinal,s.gap.level⟩
  have low : ∀ ⦃x⦄, M.mem x X → Ra_bounded_d κ x → M.mem x L :=
    fun _ xx bound => s.gap.old g.above xx bound
  have ch := s.pred.2.1.jensen_l Z hw s.gap.ordinal s.gap.level
  obtain_dep ⟨G,T,F,m,pool,real,choice,main,lift⟩ := base.reservoir_l C hw wf ch g.upper
    g.limit host low (fun f fl _ => incl f fl)
  obtain_dep ⟨_,_,_,_,lim,_,_⟩ := g.slice
  have agree (x y) (xx : M.mem x X) (bound : Ra_bounded_d κ x) (xy : Rd_entry_d x y j) :=
    real.reservoir_agree_l Z pool g.limit.1 od low main choice xx bound
      ((res.2 x y).mpr ⟨low xx bound,xy⟩)
  have fr := real.reservoir_frame_l Z pool main g.limit.1 od low choice
  have land := real.reservoir_bounded_l Z pool od low main choice hw g.limit
    ⟨base.inject.1.output_mem_of_pairMember base.move,R,τ,lim.1,s.target⟩
  refine ⟨G,T,F,m,pool,real,choice,main,lift,?_,fr,?_,land,agree⟩
  · intro t ut
    obtain_dep ⟨b,b',_,_,_,bb,ub⟩ := real.reservoir_cofinal_l Z pool main t ut
    exact ⟨b,b',bb,ub⟩
  · have rel := s.pred.1
    have cl := ja_value_closed_l K g.height s.source
    obtain_dep ⟨Q,ql,sq⟩ := ja_prod_l k cl.1 kl kl
    have sub : M.MemberSubset R Q := by
      intro p pr
      obtain_dep ⟨u,v,pair⟩ := rel.1 p pr
      obtain ⟨ui,vi⟩ := rel.2 u v ⟨p,pair,pr⟩
      exact (sq p).mpr ⟨u,g.limit.1.transitive _ s.index _ ui,v,g.limit.1.transitive _ s.index _ vi,pair⟩
    have rl := cl.2 Q ql R ⟨fun p pr => ⟨sub p pr,pr⟩,fun _ _ h => h⟩
    exact agree R R (incl R rl) ((ra_bounded_iff_l sq).mpr (.inr sub)) s.fixed

end YesMetaZFC.SetTheory.InnerModel
