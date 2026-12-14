import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundaryCore
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderGround

/-! # 读回 κ 站以前过渡图的值域

只把小值域拉回壳，既不令整张 δ 站映入壳，也不把原壳映射等同于
迭代图。δ 在背景中是 μ 的后继；小鼠的大小仅需严格小于 δ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j : M.Domain}
  {Φ : List Lr_formula}

variable (p : M.Models KP) in
set_predicate Dj_boundary_range_d / dj_boundary_range_m (δ G i T) in M using p, (kp_pair_l p) :=
  ⟪∃ f, It_map_d(G,i,δ,f) ∧ Formula.satisfies_isRange_iff(T,f)⟫

variable (p : M.Models KP) in
set_predicate Dj_boundary_leg_d / dj_boundary_leg_m (δ G i) in M using p :=
  ⟪∃ T, Dj_boundary_range_d(δ,G,i,T)⟫

noncomputable def dj_boundary_tests : List Lr_formula :=
  [⟨3,dj_boundary_at_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩,
   ⟨5,dj_boundary_history_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4),
     by simp -implicitDefEqProofs⟩,
   ⟨3,dj_boundary_leg_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩,
   ⟨4,dj_boundary_range_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩]

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (hd : M.IsHartogsNumber I δ μ) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_boundary_tests → p ∈ Φ)
include hw inf hd g read

theoremₛ Dj_hull_map_d.boundary_leg_l {D A U α L Q G H V u ν i q z y c W R}
    (h : Dj_history_d k D A U α L Q G H V) (ug : Rd_entry_d u G j)
    (sd : Dj_at_d Q H V δ δ Y W c R) (nd : M.mem ν δ) (sm : M.CardinalLessOrEqual I A ν)
    (ik : M.mem i κ) (iq : It_map_d G i δ q) (zy : Rd_entry_d z y q) :
    ∃ x, Rd_entry_d x y j := by
  let m := g.toLr_map_d
  let N := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨κ,m.src_l g.move⟩
  let b : N.Domain := ⟨u,m.src_l ug⟩
  let d : N.Domain := ⟨i,m.src_l (g.fixed i ik)⟩
  let ρ : Env N 3 := ⟨fun t => [a,b,d].get t,fun _ => a⟩
  let σ : Env M 3 := ⟨fun t => [δ,G,i].get t,fun _ => δ⟩
  have eq := m.sat_l Z hw (read _ (.tail _ (.tail _ (.head _)))) ρ σ
    (Fin.cases g.move (Fin.cases ug (Fin.cases (g.fixed i ik) (fun t => t.elim0))))
  have id' := hd.1.transitive _ g.upper _ ik
  have da := (h.index_domain δ).mpr ⟨δ,sd.1⟩
  obtain_dep ⟨w,E,P,b',L',si⟩ := h.at_l (h.diagram.order.ordinal.transitive _ da _ id')
  have fq := h.arrow_function_l iq si sd
  obtainₛ T,ran := ⟪ranₛ(q)⟫ via fq
  have lo : Dj_boundary_leg_d l a b d :=
    (dj_boundary_leg_sat_l l l.1 ρ .newest (.bound 1) (.bound 2)).mp
      (eq.mpr ((dj_boundary_leg_sat_l k k.1 σ .newest (.bound 1) (.bound 2)).mpr ⟨T,q,iq,ran⟩))
  obtain_dep ⟨T₀,low⟩ := lo
  obtain_dep ⟨S,ts⟩ := m.value_l T₀.property
  let τ : Env N 4 := ⟨fun t => [a,b,d,T₀].get t,fun _ => a⟩
  let υ : Env M 4 := ⟨fun t => [δ,G,i,S].get t,fun _ => δ⟩
  have law := m.sat_l Z hw (read _ (.tail _ (.tail _ (.tail _ (.head _))))) τ υ
    (Fin.cases g.move (Fin.cases ug (Fin.cases (g.fixed i ik) (Fin.cases ts (fun t => t.elim0)))))
  have hi : Dj_boundary_range_d k δ G i S :=
    (dj_boundary_range_sat_l k k.1 υ .newest (.bound 1) (.bound 2) (.bound 3)).mp
      (law.mp ((dj_boundary_range_sat_l l l.1 τ .newest (.bound 1) (.bound 2) (.bound 3)).mpr low))
  obtain_dep ⟨f,leg,sr⟩ := hi
  obtain rfl := h.map_unique_l iq leg
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨ξ,xd,_,small⟩ := h.small_stage_l C hw wd (ZFC.hartogs_regular_l I C hw inf hd) nd sm id' si
  have onto : M.IsSetFunctionFromTo I q E S := ⟨fq.1,fq.2.1,fun x hx =>
    (fq.2.2 x hx).imp fun t ht => ⟨(sr t).mpr ⟨x,ht.2⟩,ht.2⟩⟩
  obtain_dep ⟨_,r⟩ := ZFC.surjection_bound_l I C onto (fun t ht =>
    ((sr t).mp ht).imp fun x xt => ⟨onto.input_mem_of_pairMember xt,xt⟩)
  obtain_dep ⟨_,xs⟩ := (hd.2 ξ (hd.1.mem xd)).mp xd
  obtain_dep ⟨_,ec⟩ := ZF.exists_compositionInjection Z I small xs
  obtain_dep ⟨x,_,xy⟩ := g.capture ts (ZF.exists_compositionInjection Z I r ec) y
    ((sr y).mpr ⟨z,zy⟩)
  exact ⟨x,xy⟩

/-- 在真实内部迭代窗中回收全部 κ 子集。无需 j 是鼠的迭代图；
唯有从 κ 站向上抬升的值才须先被壳捕获。 -/
theoremₛ Dj_hull_map_d.boundary_hull_l (xy : Rd_entry_d X Y j)
    (windows : Dj_boundaries_d k δ Y) {R S} (rs : Rd_entry_d R S j) (rx : M.mem R X) :
    ∃ A, Dj_host_d δ A ∧ M.MemberSubset A Y ∧ M.mem S A ∧
      ∀ y, M.mem y A → M.MemberSubset y κ → M.mem y X := by
  let m := g.toLr_map_d
  let N := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨κ,m.src_l g.move⟩
  let b : N.Domain := ⟨X,m.src_l xy⟩
  let c : N.Domain := ⟨R,m.src_l rs⟩
  let ρ : Env N 3 := ⟨fun i => [a,b,c].get i,fun _ => a⟩
  let σ : Env M 3 := ⟨fun i => [δ,Y,S].get i,fun _ => δ⟩
  have eq := m.sat_l Z hw (read _ (.head _)) ρ σ
    (Fin.cases g.move (Fin.cases xy (Fin.cases rs (fun i => i.elim0))))
  have lo : Dj_boundary_at_d l a b c :=
    (dj_boundary_at_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
      (eq.mpr ((dj_boundary_at_sat_l k σ .newest (.bound 1) (.bound 2)).mpr (windows S ((m.mem_l Z hw rs xy).mp rx))))
  obtain_dep ⟨u,v,step⟩ := lo
  obtain_dep ⟨G,ug⟩ := m.value_l u.property
  obtain_dep ⟨H,vh⟩ := m.value_l v.property
  let τ : Env N 5 := ⟨fun i => [a,b,c,u,v].get i,fun _ => a⟩
  let υ : Env M 5 := ⟨fun i => [δ,Y,S,G,H].get i,fun _ => δ⟩
  have eq' := m.sat_l Z hw (read _ (.tail _ (.head _))) τ υ
    (Fin.cases g.move (Fin.cases xy (Fin.cases rs (Fin.cases ug
      (Fin.cases vh (fun i => i.elim0))))))
  have high : Dj_boundary_history_d k δ Y S G H :=
    (dj_boundary_history_sat_l k υ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      (eq'.mp ((dj_boundary_history_sat_l l τ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr step))
  obtain_dep ⟨D,T,U,α,L,Q,V,A,W,d,E,h,sd,ay,sa,ν,nd,sm⟩ := high.1
  have dd := sd.1
  have hist := (dj_history0_iff_l k).mp h
  have entry {s t r : N.Domain} : Rd_entry_d s t r ↔ Rd_entry_d s.val t.val r.val :=
    image_entry_iff_l (M := N) (N := M) (Subtype.val : N.Domain → M.Domain) (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l)
      (KP.exists_pair l) k.1 s t r
  have prior i (ik : M.mem i κ) : ∃ z, M.mem z κ ∧ Rd_entry_d i z H ∧ M.MemberSubset i z := by
    let s : N.Domain := ⟨i,m.src_l (g.fixed i ik)⟩
    obtain_dep ⟨z,zk,iz,sub⟩ := step.2 s ik
    have fix := g.fixed z.val zk
    exact ⟨z.val,zk,(m.entry_l Z hw (g.fixed i ik) fix vh).mp (entry.mp iz),
      KP.kp_sub_image_l Subtype.val (rt_model_full_l m.trans m.ne_l) sub⟩
  have da := (hist.index_domain δ).mpr ⟨δ,dd⟩
  obtain_dep ⟨w,kw⟩ := (hist.index_domain κ).mp (hist.diagram.order.ordinal.transitive _ da _ g.upper)
  have same : w = κ := by
    apply Z.1.eq_of_same_members
    intro t
    rw [hist.index_limit_l Z g.limit kw t]
    constructor
    · rintro ⟨i,z,ik,iz,tz⟩
      obtain_dep ⟨p,pk,ip,_⟩ := prior i ik
      obtain rfl := hist.index_function.2 _ _ _ iz ip
      exact g.limit.1.transitive _ pk _ tz
    · intro tk
      obtain_dep ⟨i,ik,ti⟩ := g.limit.2.2 t tk
      obtain_dep ⟨z,_,iz,sub⟩ := prior i ik
      exact ⟨i,z,ik,iz,sub t ti⟩
  have kk : Rd_entry_d κ κ H := same ▸ kw
  have stage := (hist.stages _ _ _ _ _ _ sd).1
  refine ⟨A,⟨stage.index,W,stage.level⟩,ay,sa,?_⟩
  intro y ya sub
  obtain_dep ⟨P,W',c',R',sk⟩ := hist.at_index_l kk
  have ka := (hist.index_domain κ).mpr ⟨κ,kk⟩
  have yp := (hist.subsets_l Z (.inr g.upper) sk sd sub).mpr ya
  obtain_dep ⟨i,p,z,ik,ip,zy⟩ := hist.lift_l Z g.limit sk yp
  obtain_dep ⟨f,leg⟩ := hist.map_l ka da (.inr g.upper)
  obtain_dep ⟨t,ta,yt⟩ := (hist.arrow_function_l leg sk sd).2.2 y yp
  obtain_dep ⟨q,iq⟩ := hist.map_l (hist.diagram.order.ordinal.transitive _ ka _ ik) da
    (.inr (hd.1.transitive _ g.upper _ ik))
  have zt := hist.diagram.comp i κ δ p f q ip leg iq z y t zy yt
  obtain_dep ⟨x,xt⟩ := g.boundary_leg_l C hw inf hd read hist ug sd nd sm ik iq zt
  have xx := (m.mem_l Z hw xt xy).mpr (ay t ta)
  let φ : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
  let env (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => b⟩
  have delta : φ.IsDelta0 := .atom ..
  have close : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have trans := hist.delta_l Z leg sk sd delta close (env y κ) (env t δ)
    (Fin.cases yt (fun _ => hist.critical _ _ _ _ _ leg sk.1 sd.1))
  have pull := m.delta_l Z hw φ close delta (env x κ) (env t δ)
    (Fin.cases xt (fun _ => g.move))
  have xk : M.MemberSubset x κ := (Formula.satisfies_subset_iff ..).mp
    (pull.mpr (trans.mp ((Formula.satisfies_subset_iff ..).mpr sub)))
  have same r (rk : M.mem r κ) : M.mem r y ↔ M.mem r x :=
    (hist.mem_iff_l leg (hist.fixed_l Z leg sk.1 rk) yt).trans
      (m.mem_l Z hw (g.fixed r rk) xt).symm
  have e := Z.1.eq_of_same_members x y fun r =>
    ⟨fun rx => (same r (xk r rx)).mpr rx,fun ry => (same r (sub r ry)).mp ry⟩
  exact e ▸ xx

end YesMetaZFC.SetTheory.InnerModel
