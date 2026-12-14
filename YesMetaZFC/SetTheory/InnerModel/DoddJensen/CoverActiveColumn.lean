import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundaryColumn

/-! # 由内部程序给出的临界列

由代表的恒等行和比较表把新子集写成实际旧码像的一列，再在同一
迭代窗内截到 κ。未把内部程序代表替换成源层中已有的函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j H G r T F m c A W N : M.Domain}
    {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c H W N}

theoremₛ Dj_color_table_d.active_column_l (tab : Dj_color_table_d k ω κ A X δ Y r src G T F m)
    (kh : M.mem κ H) (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) :
    ∃ R S a, Rd_entry_d R S r ∧ M.mem a δ ∧ ∀ ξ, M.mem ξ u ↔ Rd_entry_d ξ a S := by
  have s := tab.real
  obtain_dep ⟨x,xu⟩ := s.onto_l Z ut
  obtain_dep ⟨g,gg,same⟩ := tab.id
  have id i x (ix : Rd_entry_d i x g) : i = x :=
    (fn0_function_l k (s.functions _ gg)).1.2 i i x
      (same _ ((s.functions _ gg).bound_l ix).1) ix
  obtain ⟨_,coords⟩ := s.id_value_l Z tab.main gg id tab.choice kh ok od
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

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c H W N}
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (hd : M.IsHartogsNumber I δ μ) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_boundary_tests → p ∈ Φ)
    (xy : Rd_entry_d X Y j) (res : M.IsRestrictionOf I r j X)
    (windows : Dj_boundaries_d k δ Y)
    (tab : Dj_color_table_d k ω κ A X δ Y r src G T F m) (kh : M.mem κ H)
include hw inf hd g read xy res windows tab kh

theoremₛ Dj_color_table_d.active_trace_l {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) :
    ∃ D, M.mem D X ∧ ∀ i, M.mem i D ↔ M.mem i κ ∧ M.mem i u := by
  obtain_dep ⟨R,S,a,rs,ad,col⟩ := tab.active_column_l Z kh g.limit.1 hd.1 ut ud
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
