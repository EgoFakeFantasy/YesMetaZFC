import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeSet
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift

/-! # 活跃探针在初等图与真实迭代图上往返 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U α c V β z u a i s : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ dj_cut_probe_read_l
    (sx : Spred_d I c X U V) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l I (R := V) sx.1.2.1) 5) :
    Formula.satisfies ρ pr_swt_m ↔ Dj_cut_probe_d k X U (ρ.bound 0).val
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val := by
  change Formula.satisfies ρ (rt_exists_m 4
    (pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 5)
      (.bound 6) (.bound 7) (.bound 8))) ↔ _
  simp only [rt_exists_m, Formula.satisfies_exists_iff, pr_swc_sat_l k sx tr]
  constructor
  · rintro ⟨B,D,S,W,h⟩
    exact ⟨B.val,B.property,D.val,D.property,S.val,S.property,W.val,W.property,h⟩
  rintro ⟨B,bx,D,dx,S,sx,W,wx,h⟩
  exact ⟨⟨B,bx⟩,⟨D,dx⟩,⟨S,sx⟩,⟨W,wx⟩,h⟩

theoremₛ Spred_s1map_d.probe_l {d Y B S j x y p q a' i' t}
    (sx : Spred_d I c X U V) (sy : Spred_d I d Y B S)
    (f : Spred_s1map_d I c V d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (xy : Rd_entry_d x y j) (pq : Rd_entry_d p q j) (aa : Rd_entry_d a a' j)
    (ii : Rd_entry_d i i' j) (st : Rd_entry_d s t j) :
    Dj_cut_probe_d k X U x p a i s ↔ Dj_cut_probe_d k Y B y q a' i' t := by
  let ρ : Env (smdl_structure_l I (R := V) sx.1.2.1) 5 :=
    ⟨fun u => [⟨x,f.inject.1.input_mem_of_pairMember xy⟩,⟨p,f.inject.1.input_mem_of_pairMember pq⟩,
      ⟨a,f.inject.1.input_mem_of_pairMember aa⟩,⟨i,f.inject.1.input_mem_of_pairMember ii⟩,
      ⟨s,f.inject.1.input_mem_of_pairMember st⟩].get u,fun _ => ⟨x,f.inject.1.input_mem_of_pairMember xy⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 5 :=
    ⟨fun u => [⟨y,f.inject.1.output_mem_of_pairMember xy⟩,⟨q,f.inject.1.output_mem_of_pairMember pq⟩,
      ⟨a',f.inject.1.output_mem_of_pairMember aa⟩,⟨i',f.inject.1.output_mem_of_pairMember ii⟩,
      ⟨t,f.inject.1.output_mem_of_pairMember st⟩].get u,fun _ => ⟨y,f.inject.1.output_mem_of_pairMember xy⟩⟩
  have same : ∀ u, Rd_entry_d (ρ.bound u).val (η.bound u).val j :=
    Fin.cases xy (Fin.cases pq (Fin.cases aa (Fin.cases ii (Fin.cases st (fun j => j.elim0)))))
  exact (dj_cut_probe_read_l Z sx tx ρ).symm.trans
    ((f.source _ pr_swt_closed_l pr_swt_sigma1_l ρ η same).trans (dj_cut_probe_read_l Z sy ty η))

theoremₛ Dj_iterate_d.probe_pass_l {D j θ Y W}
    (p : Dj_iterate_d k D X U j θ Y W) (sub : M.MemberSubset U X)
    (bd : M.mem β D) (ux : M.mem u X) (ax : M.mem a X)
    (ix : M.mem i X) (sx : M.mem s X)
    (probe : ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s) :
    ∃ u' a' i' s', M.mem β Y ∧ M.mem u' Y ∧ M.mem a' Y ∧ M.mem i' Y ∧ M.mem s' Y ∧
      ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k Y W x u' a' i' s' := by
  obtain_dep ⟨α,L,Q,G,R,A,c,S,ha,p,si⟩ := p
  have h := (dj_history0_iff_l k).mp p
  obtainₛ o, zero := ⟪∅[M]⟫
  have hj := ha.predecessor_mem
  have ho := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨j,hj⟩ zero
  have oj : o = j ∨ M.mem o j := (h.diagram.order.ordinal.compare_eq_l Z.1 ho hj).elim
    Or.inl (fun t => t.elim Or.inr (fun jo => (zero j jo).elim))
  obtain_dep ⟨d,T,root⟩ := h.root_at_l ⟨j,hj⟩ zero
  obtain_dep ⟨f,leg⟩ := h.map_l ho hj oj
  have src := h.trace_model_l Z sub root
  have dst := h.trace_model_l Z sub si
  have ff := (h.elementary_l Z).arrows o j f d X U T c Y W S leg root.2.2.1 si.2.2.1 src.2 dst.2
  obtain_dep ⟨u',uy,uu⟩ := ff.inject.1.2.2 _ ux
  obtain_dep ⟨a',ay,aa⟩ := ff.inject.1.2.2 _ ax
  obtain_dep ⟨i',iy,ii⟩ := ff.inject.1.2.2 _ ix
  obtain_dep ⟨s',sy,ss⟩ := ff.inject.1.2.2 _ sx
  have st := (h.stages _ _ _ _ _ _ root).1
  obtain_dep ⟨_,_,lx⟩ := st.level
  obtain_dep ⟨_,_,ly⟩ := (h.stages _ _ _ _ _ _ si).1.level
  refine ⟨u',a',i',s',ff.inject.1.output_mem_of_pairMember (h.fixed_l Z leg root.1 bd),uy,ay,iy,sy,?_⟩
  intro x
  rw [probe x]
  exact and_congr_right fun xb => ff.probe_l Z src.2 dst.2 (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    (h.fixed_l Z leg root.1 (st.ordinal.transitive β bd x xb)) uu aa ii ss

end YesMetaZFC.SetTheory.InnerModel
