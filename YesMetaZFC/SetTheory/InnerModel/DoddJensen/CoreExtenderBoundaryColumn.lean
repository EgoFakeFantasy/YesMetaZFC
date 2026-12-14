import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundaryHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirLanding

/-! # 整层坍塌的每个 δ 子集在 κ 处的迹

先把子集写成 r(R) 的一列。对整张表 r(R) 而非任意给定的列参数
选取同一个迭代窗；取列和在 κ 截断都在这个内部 Jensen 层中完成。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j H G r T F m : M.Domain}
  {Φ : List Lr_formula}

theoremₛ Dj_real_d.boundary_column_l (Z : M.Models ZF)
    (s : Dj_real_d (ZF.modelsKP Z) κ X δ δ Y r H G T F) (pool : Dj_pool_d H κ H G)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
    {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) :
    ∃ R S a, Rd_entry_d R S r ∧ M.mem a δ ∧ ∀ ξ, M.mem ξ u ↔ Rd_entry_d ξ a S := by
  obtain_dep ⟨x,xu⟩ := s.onto_l Z ut
  obtain_dep ⟨g,gg,_,coords⟩ := s.reservoir_ids_l Z pool ok od low
  obtain_dep ⟨R,S,rs,high,read⟩ := s.square_matrix_l Z (s.member _ _ gg x.member)
  refine ⟨R,S,x.pt,rs,x.index,?_⟩
  intro ξ
  by_cases xd : M.mem ξ δ
  · apply s.matrix_l Z (x := ⟨g,ξ,gg,xd⟩) (coords ξ xd) xu rs
    intro l i b a lb ia
    have fg := s.functions _ gg
    have fx := s.functions _ x.member
    exact (read l (fg.bound_l lb).1 i (fx.bound_l ia).1).trans (dj_apply_iff_l fg fx lb ia M.mem)
  · exact iff_of_false (fun hu => xd (ud ξ hu)) (fun hi => xd (high ξ x.pt hi))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (hd : M.IsHartogsNumber I δ μ) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_boundary_tests → p ∈ Φ)
    (xy : Rd_entry_d X Y j) (res : M.IsRestrictionOf I r j X)
    (windows : Dj_boundaries_d k δ Y)
    (s : Dj_real_d k κ X δ δ Y r H G T F) (pool : Dj_pool_d H κ H G)
    (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
include hw inf hd g read xy res windows s pool low

theoremₛ Dj_real_d.boundary_trace_l {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) :
    ∃ D, M.mem D X ∧ ∀ i, M.mem i D ↔ M.mem i κ ∧ M.mem i u := by
  obtain_dep ⟨R,S,a,rs,ad,col⟩ := s.boundary_column_l Z pool g.limit.1 hd.1 low ut ud
  have ⟨rx,jr⟩ := (res.2 R S).mp rs
  obtain_dep ⟨A,host,_,sa,old⟩ := g.boundary_hull_l C hw inf hd read xy windows jr rx
  have tr := host.trans_l Z
  have ua := host.closed_l Z .fiber S a S sa (tr _ host.1 _ ad) sa u col
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => u,fun _ => u⟩
  obtain_dep ⟨_,_,oa,la⟩ := host.2
  obtain_dep ⟨D,da,sep⟩ := ja_separation_l Z oa la (tr _ host.1 _ g.upper) φ ρ (fun _ => ua)
  exact ⟨D,old D da (fun i id => ((sep i).mp id).1),sep⟩

end YesMetaZFC.SetTheory.InnerModel
