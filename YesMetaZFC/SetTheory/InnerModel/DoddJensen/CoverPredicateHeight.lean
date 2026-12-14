import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateGap

/-! # 首个有界缺口在整个反射壳以上

只要层高尚在壳内，它的有界编码便仍在原来的 Jη[R] 中。原因是其像
既在同一谓词的某个 Jensen 层中，又在 K 内具有遗传大小小于 τ。
这不要求 R 生成整个 H^K(τ)，也不假定壳与 K 在 κ 上一致。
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
local_alias "H" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable {t : H.Domain} (ct : H.IsCardinal J t)
  (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (s : Dj_predicate_gap_d k ω δ κ η t.val j i R L N a X Y)
include ct g s

theoremₛ Dj_predicate_gap_d.closed_l (ob : M.IsOrdinal b) (bb : M.mem b B)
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
  have cy := (s.pred.2.1.jensen_l Z hw oc lv).transitive_l Z yv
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
  have it := lim.1.transitive κ kt i s.index
  let u : H.Domain := ⟨v,t.property.transitive_l Z vt⟩
  have hy := dj_bounded_hered_l C hw wt ct (v := u) vt prod cy
    ((ra_bounded_iff_l prod).mp ((sat v y).mp (eq.mp ((sat r x).mpr low))))
  exact (m.mem_l Z hw xy s.image).mpr ((s.pred.2.1.predicate_part_l C hw wt ct it s.target
    s.pred.1 y).mpr ⟨hy,c,V,oc,lv,yv⟩)

theoremₛ Dj_predicate_gap_d.above_hull_l {q T V} (cap : M.MemberSubset q η)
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

end YesMetaZFC.SetTheory.InnerModel
