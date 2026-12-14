import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReservoir
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 常值图上的实际谓词和层值

允许源谓词 R 与目标谓词 S 不同；只需常值图实际将 R 送至 S。这里的目标可先仅知传递；
不必把整个长超幂预设为 J[R] 的层。符号 X 对应首次缺口前驱，m 为常值图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X δ T m R S a η L : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (s : Dj_bounded_map_d X T m) (fr : Dj_frame_d k κ X δ T m)
  (rr : Rd_entry_d R S m)
include s fr rr

/-- 用实际谓词像：每个截迹是以源、目标相应关系为参数的有界公式。 -/
theoremₛ Dj_bounded_map_d.predicate_finite_l : Ra_fin_map_d k X R T S m := by
  refine ⟨fr.inject,fun ax by' => s.member_l ax by',?_,?_,?_⟩
  · intro b v bv tb
    let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    have test := s.delta (Formula.isTransitive_delta0 (.newest : Term 1))
      (Formula.isTransitive_freeClosed _ rfl) (ρ b) (ρ v) (fun _ => bv)
    exact (Formula.satisfies_isTransitive_iff ..).mp (test.mp ((Formula.satisfies_isTransitive_iff ..).mpr tb))
  · intro b c v w bv cw cut
    let ρ (d b c : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases b (fun _ => c)),fun _ => d⟩
    let φ : Formula 1 3 := ra_cut_m (.bound 0) (.bound 1) (.bound 2)
    have read d b c : Formula.satisfies (ρ d b c) φ ↔ Ra_cut_d d b c := ra_cut_sat_l ..
    have eq := s.delta (φ := φ) (ra_cut_delta_l ..) (ra_cut_m_freeClosed _ _ _ rfl rfl rfl)
      (ρ R b c) (ρ S v w) (Fin.cases rr (Fin.cases bv (fun _ => cw)))
    exact (read S v w).mp (eq.mp ((read R b c).mpr cut))
  · intro r b c d e v w y z bv cw dy ez val
    let ρ (b c d e : M.Domain) : Env M 4 := ⟨fun i => [b,c,d,e].get i,fun _ => b⟩
    let ψ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have read b c d e : Formula.satisfies (ρ b c d e) ψ ↔ Rd_fun_d r b c d e := rd_graph_sat_l k ..
    have eq := s.delta (φ := ψ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
      (ρ b c d e) (ρ v w y z) (Fin.cases bv (Fin.cases cw (Fin.cases dy (Fin.cases ez (fun i => i.elim0)))))
    exact (read v w y z).mp (eq.mp ((read b c d e).mpr val))

/-- η 远高于 κ；其像 ν 高于 δ，且 m(Jη[R]) 确为 Jν[S]。 -/
theoremₛ Dj_bounded_map_d.predicate_level_l (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
    (ea : M.mem η a) (ke : M.mem κ η) (ll : Ja_value_d R η L) :
    ∃ ν V, Rd_entry_d η ν m ∧ Rd_entry_d L V m ∧ M.mem δ ν ∧ M.IsOrdinal ν ∧
      Ja_value_d S ν V ∧ M.mem V T := by
  have rx := s.graph.bound_l rr
  obtain_dep ⟨c,P,sx⟩ := spred_exists_l I Z ⟨R,rx.1⟩ (s.source _ rx.1)
  obtain_dep ⟨d,Q,sy⟩ := spred_exists_l I Z ⟨S,rx.2⟩ (s.target _ rx.2)
  have fm := s.predicate_finite_l Z fr rr
  have f := fm.s0_l Z ⟨a,oa,lx⟩ s.target sx sy
  obtain_dep ⟨ν,_,ev⟩ := s.graph.2.1 η (ja_value_ordinals_l K oa lx η ea)
  obtain_dep ⟨V,vt,lv⟩ := s.graph.2.1 L (ja_value_mem_l K ea ll lx)
  obtain ⟨ov,qv⟩ := Spred_s0map_d.level_l I Z sx sy f s.source s.target
    (ja_value_closed_l K oa lx) ev lv (oa.mem ea) ll
  exact ⟨ν,V,ev,lv,(s.member_l fr.move ev).mp ke,ov,qv,vt⟩

end YesMetaZFC.SetTheory.InnerModel
