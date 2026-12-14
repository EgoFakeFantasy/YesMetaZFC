import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCritical

/-! # 整层长超幂的共尾性、恒等代表与低子集

不要求代表的值域被 H 中同一个预定的集合包住。常值项在整层上给出
共尾图；对每个实际代表，取它在 H 内的精确值域。用恒等代表识别
全部坐标和低子集，特别得到常值 κ 的坍塌值为 δ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H G X δ Y j T F m : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_real_d
variable (s : Dj_real_d k κ X δ δ Y j H G T F)
  (pool : Dj_pool_d H κ H G) (main : Dj_principal_d κ δ H G T F m)
include s pool main

/-- 逐点取值于 B 的项落在常值 B 的坍塌像中。 -/
theoremₛ reservoir_inside_l {t B B' : M.Domain} {x : Dj_term_m G δ}
    (xt : x.value F t) (bb : Rd_entry_d B B' m) (fn : Fn0_d κ B x.fn) : M.mem t B' := by
  obtain_dep ⟨g,gg,con⟩ := pool.self_constant_l Z (main.1.bound_l bb).1
  have gb := s.const_at_l Z main x.index gg con bb
  let y : Dj_term_m G δ := ⟨g,x.pt,gg,x.index⟩
  apply (s.member_l Z xt (y := y) gb).mpr
  obtain_dep ⟨ζ,p,q,zd,xp,yq⟩ := s.joint x.index x.index
  apply (s.test_l Z zd xp yq (s.member _ _ x.member gg)).mpr
  refine (s.principal_l Z zd).mono_l fun _ _ i a hi ha => ?_
  obtain_dep ⟨u,ub,iu⟩ := fn.2.1 i (xp.1.bound_l hi).2
  exact ⟨u,B,iu,con a (yq.1.bound_l ha).2,ub⟩

/-- 每个目标对象都属于某个源中 κ 小集的像，给出同一个满射。 -/
theoremₛ reservoir_range_l : ∀ t, M.mem t T → ∃ S S' f,
    M.mem S H ∧ M.mem f H ∧ Fn0_d κ S f ∧
    (∀ a, M.mem a S → ∃ i, M.mem i κ ∧ Rd_entry_d i a f) ∧
    Rd_entry_d S S' m ∧ M.mem t S' := by
  intro t tt
  obtain_dep ⟨x,xt⟩ := s.onto_l Z tt
  obtain ⟨fn,fh⟩ := (pool.2 _).mp x.member
  obtain_dep ⟨S,sh,ran⟩ := (pool.1.closed_l Z).exists_l k .range fh fh fh
  have fs := fn.retarget_l (C := S) (fun i a ia => (ran a).mpr ⟨i,ia⟩)
  obtain_dep ⟨S',_,ss⟩ := main.1.2.1 S sh
  refine ⟨S,S',x.fn,sh,fh,fs,?_,ss,s.reservoir_inside_l Z pool main xt ss fs⟩
  intro a ha
  obtain_dep ⟨i,ia⟩ := (ran a).mp ha
  exact ⟨i,(fn.bound_l ia).1,ia⟩

/-- 也可把一个代表的值域包在含有 κ 的传递小容器中。 -/
theoremₛ reservoir_cofinal_l : ∀ t, M.mem t T → ∃ B B',
    M.mem B H ∧ M.TransitiveSet B ∧ M.mem κ B ∧ Rd_entry_d B B' m ∧ M.mem t B' := by
  intro t tt
  obtain_dep ⟨x,xt⟩ := s.onto_l Z tt
  obtain_dep ⟨B,P,bh,tb,kb,q,_,hit⟩ := pool.tile_l Z (fun _ : Fin 1 => x.fn) (fun _ => x.member)
  obtain_dep ⟨B',_,bb⟩ := main.1.2.1 B bh
  exact ⟨B,B',bh,tb,kb,bb,s.reservoir_inside_l Z pool main xt bb ((q.2 _).mp (hit 0)).1⟩

variable (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
  (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
include ok od low

omit main in
/-- 用原层的 κ² 码精确还原每个支撑坐标。 -/
theoremₛ reservoir_ids_l :
    ∃ g, M.mem g G ∧ (∀ i a, Rd_entry_d i a g → i = a) ∧
      ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ := by
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have stock := pool.stock_l Z
  obtain_dep ⟨g,gg,id⟩ := stock.identity_l Z ((pool.1.trans_l Z) κ pool.1.1)
  exact ⟨g,gg,id,s.coordinates_l Z stock sq (pool.1.product_l Z pool.1.1 pool.1.1 sq)
    (fun _ rq rh => low rh ((ra_bounded_iff_l sq).mpr (.inr rq))) (fun _ _ _ _ _ h => h)
    gg id ok od⟩

/-- 原指标图与常值图逐 κ 子集同像。特别不要求 H ∩ δ = κ。 -/
theoremₛ reservoir_subset_l {A B} (ah : M.mem A H) (ak : M.MemberSubset A κ)
    (ab : Rd_entry_d A B j) : Rd_entry_d A B m := by
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  obtain_dep ⟨g,gg,id,coords⟩ := s.reservoir_ids_l Z pool ok od low
  obtain_dep ⟨v,vt,av⟩ := main.1.2.1 A ah
  obtain_dep ⟨_,f,fg,con,η,yd,fv⟩ := (main.2 A v).mp av
  let y : Dj_term_m G δ := ⟨f,η,fg,yd⟩
  have below : M.MemberSubset v δ := by
    intro u uv
    obtain_dep ⟨x,xu⟩ := s.onto_l Z (s.trans_l Z _ vt _ uv)
    obtain_dep ⟨ξ,xd,hu⟩ := s.ordinal_rep_l Z (pool.stock_l Z) sq
      (pool.1.product_l Z pool.1.1 pool.1.1 sq)
      (fun _ rq rh => low rh ((ra_bounded_iff_l sq).mpr (.inr rq))) (fun _ _ _ _ _ h => h)
      gg id xu (y := y) fv uv (by
        intro _ w i z _ iz wz
        exact ak w ((fn0_function_l k (s.functions _ fg)).1.2 i z A iz
          (con i ((s.functions _ fg).bound_l iz).1) ▸ wz))
    let t : Dj_term_m G δ := ⟨g,ξ,gg,xd⟩
    exact (s.eq_l Z (x := t) (y := t) (coords ξ xd) hu).mpr (s.refl_l Z t) ▸ xd
  have bd : M.MemberSubset B δ := by
    have law := s.delta (p := Formula.subset (.newest : Term 2) (.bound 1))
      (.atom ..) (by simp -implicitDefEqProofs)
      ⟨Fin.cases A (fun _ => κ),fun _ => A⟩ ⟨Fin.cases B (fun _ => δ),fun _ => B⟩
      (Fin.cases ab (fun _ => s.move))
    simp only [Formula.satisfies_subset_iff] at law
    exact law.mp ak
  have fn := s.inject.1
  have ax := fn.input_mem_of_pairMember ab
  obtain_dep ⟨P,px,prod⟩ := s.closed.exists_l k .prod ax (fn.input_mem_of_pairMember s.move) ax
  obtain_dep ⟨R,_,pr⟩ := fn.2.2 P px
  let φ := rd_graph_m .prod (.newest : Term 3) (.bound 1) .newest (.bound 2)
  let ρ (a b d : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => d)),fun _ => a⟩
  have law a b d : Formula.satisfies (ρ a b d) φ ↔ Rd_fun_d .prod a b a d := rd_graph_sat_l k ..
  have test := s.delta (p := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ A κ P) (ρ B δ R) (Fin.cases ab (Fin.cases s.move (fun _ => pr)))
  have out := (law B δ R).mp (test.mp ((law A κ P).mpr prod))
  have read {D a b : M.Domain} (p : Rd_fun_d .prod a b a D) (i l : M.Domain) (lb : M.mem l b) :
      Rd_entry_d i l D ↔ M.mem i a := by
    constructor
    · rintro ⟨t,tag,td⟩
      obtain_dep ⟨_,_,ha,_,pair⟩ := (p t).mp td
      exact (kpair_injective_l M pair tag).1 ▸ ha
    · intro ia
      obtain_dep ⟨t,pair⟩ := I.total i l
      exact ⟨t,pair,(p t).mpr ⟨i,l,ia,lb,pair⟩⟩
  have eq : v = B := by
    apply Z.1.eq_of_same_members
    intro ξ
    by_cases xd : M.mem ξ δ
    · refine (s.matrix_l Z (x := ⟨g,ξ,gg,xd⟩) (y := y) (coords ξ xd) fv pr ?_).trans (read out ξ η yd)
      intro i l w z iw lz
      have lk := ((s.functions _ fg).bound_l lz).1
      have za := (fn0_function_l k (s.functions _ fg)).1.2 l z A lz (con l lk)
      rw [← id i w iw,za]
      exact read prod i l lk
    · exact iff_of_false (fun hv => xd (below ξ hv)) (fun hb => xd (bd ξ hb))
  exact eq ▸ av

/-- 整层的常值图本身是 κ → δ 的有界框架。 -/
theoremₛ reservoir_frame_l (choice : Dj_choice_d κ X G) :
    Dj_frame_d k κ H δ T m := by
  have move := s.reservoir_subset_l Z pool main ok od low pool.1.1 (fun _ h => h) s.move
  have stock := pool.stock_l Z
  exact ⟨move,s.principal_inj_l Z main,pool.1.closed_l Z,
    fun d c => s.principal_delta_l Z main choice d c,stock.sep,fun φ ρ => stock.select pool.1.1 φ ρ⟩

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
