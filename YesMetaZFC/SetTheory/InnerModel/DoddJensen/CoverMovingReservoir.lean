import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingReserve

/-! # 两种子同壳的首漏层高度与带谓词常值图

先用目标谓词下的遗传界排除源壳内每个有界新码，再用所得前驱层的
全部 κ² 关系作测试。此处只在相应的长良基已验证时产生实际长超幂。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η θ R S L N B j A a X Y b U r x z D : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
local_alias "H" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
section
variable {t : H.Domain} (ct : H.IsCardinal J t)
  (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (s : Dj_moving_gap_d k ω δ κ η t.val θ j R S L N a X Y)
include ct g s

private theoremₛ Dj_moving_gap_d.closed_l (ob : M.IsOrdinal b) (bb : M.mem b B)
    (lu : Ja_value_d R b U) (xu : M.mem x U) (re : M.mem r η)
    (low : Ra_bounded_d r x) : M.mem x L := by
  have m := g.toLr_map_d
  obtain_dep ⟨c,bc⟩ := m.value_l bb
  obtain_dep ⟨V,uv,lv⟩ := s.levels bc lu
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans U (m.src_l uv) x xu)
  obtain_dep ⟨v,rv⟩ := m.value_l (m.trans η (m.src_l g.image) r re)
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have oc := map.ordinal_l Z hw m.trans tr src dst bc ob
  have yv := (m.mem_l Z hw xy uv).mp xu
  have cy := (s.upperPred.2.1.jensen_l Z hw oc lv).transitive_l Z yv
  have vt := (m.mem_l Z hw rv g.image).mp re
  let φ := ra_bounded_m (.newest : Term 2) (.bound 1)
  let ρ (q u : M.Domain) : Env M 2 := ⟨Fin.cases q (fun _ => u),fun _ => q⟩
  have sat q u : Formula.satisfies (ρ q u) φ ↔ Ra_bounded_d q u := ra_bounded_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
    (ρ r x) (ρ v y) (Fin.cases rv (fun _ => xy))
  obtainₛ P, prod := ⟪v ×ₖ v⟫
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have kt := lim.1.transitive _ dt κ g.upper
  have wt := ordinal_down_l k (hw.isOrdinal k) lim.1 (hw.subset_limitOrdinal k g.limit) kt
  let u : H.Domain := ⟨v,t.property.transitive_l Z vt⟩
  have hy := dj_bounded_hered_l C hw wt ct (v := u) vt prod cy
    ((ra_bounded_iff_l prod).mp ((sat v y).mp (eq.mp ((sat r x).mpr low))))
  exact (m.mem_l Z hw xy s.image).mpr ((s.upperPred.2.1.predicate_part_l C hw wt ct dt s.target
    s.upperPred.1 y).mpr ⟨hy,c,V,oc,lv,yv⟩)

theoremₛ Dj_moving_gap_d.above_hull_l {q T V} (cap : M.MemberSubset q η)
    (gap : Ra_first_gap_d R q L b T V) {u} (ub : M.mem u B) (ou : M.IsOrdinal u) :
    M.mem u b := by
  have out : ¬ M.mem b B := by
    intro bb
    obtain_dep ⟨c,oc,bc⟩ := KP.ordinal_successor_l k gap.ordinal
    have m := g.toLr_map_d
    have cl := rt_rd_closed_l m.trans m.ne_l (KPi.models_iff_l.mp m.native).1 k
    have cb := rd_succ_closed_l k cl bb bc
    obtain_dep ⟨T',lt⟩ := ja_value_exists_l K R c
    obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal bc gap.level lt)
    obtain_dep ⟨r,rq,x,xv,low,fresh⟩ := gap.new
    exact fresh (s.closed_l C hw ct g oc cb lt xv (cap r rq) low)
  rcases KP.ordinal_trichotomy_l k ou gap.ordinal with eq | lt | gt
  · exact (out (eq ▸ ub)).elim
  · exact lt
  · exact (out (g.trans u ub b gt)).elim

end

variable {τ : M.Domain} (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (s : Dj_moving_gap_d k ω δ κ η τ θ j R S L N a X Y)
include hw g s

/-- 壳所保留的完整初等图给出全部 δ 坐标及公共投影。 -/
theoremₛ Dj_moving_gap_d.frame_l (elem : Dj_elementary_d k ω L N j) :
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

/-- 由首缺口的 old 字段实际取得长超幂的全部测试；R 的真实像就是目标 S。 -/
theoremₛ Dj_moving_gap_d.reservoir_l
    (res : M.IsRestrictionOf I r j L) (base : Dj_frame_d k κ L δ N r)
    (wf : Dj_long_wf_d k ω κ r δ) (od : M.IsOrdinal δ) :
    ∃ G T F m, Dj_pool_d X κ X G ∧ Dj_real_d k κ L δ δ N r X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m ∧
      Ra_cofinal_d T m ∧ Dj_frame_d k κ X δ T m ∧ Rd_entry_d R S m ∧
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
    ⟨base.inject.1.output_mem_of_pairMember base.move,S,τ,lim.1,s.target⟩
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
      exact (sq p).mpr ⟨u,ui,v,vi,pair⟩
    have rl := cl.2 Q ql R ⟨fun p pr => ⟨sub p pr,pr⟩,fun _ _ h => h⟩
    exact agree R S (incl R rl) ((ra_bounded_iff_l sq).mpr (.inr sub)) s.moved

end YesMetaZFC.SetTheory.InnerModel
