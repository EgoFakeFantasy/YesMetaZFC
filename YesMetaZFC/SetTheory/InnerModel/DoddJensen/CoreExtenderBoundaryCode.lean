import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundaryColumn

/-! # 整层长超幂在临界点处不增加子集或二元关系

先取有界关系的二坐标合码，再回收一元码在 κ 的迹，最后仅用源层
的有界分离解码。无需断言整个坍塌模型位于 Y 或 j 的值域中。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j H G r T F m : M.Domain}
  {Φ : List Lr_formula}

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
    (main : Dj_principal_d κ δ H G T F m) (choice : Dj_choice_d κ X G)
include hw inf hd g read xy res windows s pool low main choice

theoremₛ Dj_real_d.boundary_bounded_l :
    ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X := by
  intro u ut bound
  have land {D} (dt : M.mem D T) (dd : M.MemberSubset D δ) :=
    s.boundary_trace_l C hw inf hd g read xy res windows pool low dt dd
  have inc := hd.1.transitive _ g.upper
  rcases bound with unary | binary
  · obtain_dep ⟨D,dx,spec⟩ := land ut (fun i hi => inc i (unary i hi))
    have e : D = u := Z.1.eq_of_same_members D u fun i => (spec i).trans
      ⟨fun h => h.2,fun h => ⟨unary i h,h⟩⟩
    exact e ▸ dx
  have lk := g.limit
  have od := hd.1
  obtain_dep ⟨_,_,oa,l⟩ := pool.1.2
  obtain_dep ⟨p,q,ph,qh,fp,fq,hit⟩ := ja_coordinates_l Z hw oa l lk pool.1.1
  obtain_dep ⟨P,_,pp⟩ := s.inject.1.2.2 p (low ph (.inr fp.1))
  obtain_dep ⟨Q,_,qq⟩ := s.inject.1.2.2 q (low qh (.inr fq.1))
  have fp' := s.function_l Z pp fp
  have fq' := s.function_l Z qq fq
  have fr := s.reservoir_frame_l Z pool main lk.1 od low choice
  have mp := s.reservoir_agree_l Z pool lk.1 od low main choice ph (.inr fp.1) pp
  have mq := s.reservoir_agree_l Z pool lk.1 od low main choice qh (.inr fq.1) qq
  obtain_dep ⟨_,_,_,_,_,bb,ub⟩ := s.reservoir_cofinal_l Z pool main u ut
  obtain_dep ⟨D,dt,dd,cut⟩ := fr.reservoir_cut_l Z (s.trans_l Z) mp mq bb ub
  obtain_dep ⟨J,jx,tr⟩ := land dt dd
  have kx := s.inject.1.input_mem_of_pairMember s.move
  have px := s.inject.1.input_mem_of_pairMember pp
  have qx := s.inject.1.input_mem_of_pairMember qq
  have fixed {i a f f'} (ff : Rd_entry_d f f' r) (ik : M.mem i κ) (ak : M.mem a κ)
      (ia : Rd_entry_d i a f) : Rd_entry_d i a f' :=
    (g.toLr_map_d.entry_l Z hw (g.fixed i ik) (g.fixed a ak) ((res.2 f f').mp ff).2).mp ia
  have localCut i (ik : M.mem i κ) a (ak : M.mem a κ) b (bk : M.mem b κ)
      (ia : Rd_entry_d i a p) (ib : Rd_entry_d i b q) :
      M.mem i J ↔ Rd_entry_d a b u := by
    have id := inc i ik
    have ad := inc a ak
    have bd := inc b bk
    have ip := fixed pp ik ak ia
    have iq := fixed qq ik bk ib
    rw [tr i,and_iff_right ik,cut i id]
    constructor
    · rintro ⟨a',ad',b',bd',ia',ib',abu⟩
      obtain rfl := fp'.2.2 i id a ad a' ad' ip ia'
      obtain rfl := fq'.2.2 i id b bd b' bd' iq ib'
      exact abu
    exact fun abu => ⟨a,ad,b,bd,ip,iq,abu⟩
  obtain_dep ⟨E,ex,sq⟩ := ja_prod_l k s.closed kx kx
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (Formula.existsMem (.bound 4) (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 6))
          (rd_entry0_m (.bound 2) .newest (.bound 7))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj
      (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 4 := ⟨Fin.cases J (Fin.cases κ (Fin.cases p (fun _ => q))),fun _ => J⟩
  have read z : φ.denote ρ z ↔ ∃ i, M.mem i J ∧ ∃ a, M.mem a κ ∧ ∃ b, M.mem b κ ∧
      KPair_d M z a b ∧ Rd_entry_d i a p ∧ Rd_entry_d i b q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨V,vx,spec⟩ := s.sep ex φ ρ
    (Fin.cases jx (Fin.cases kx (Fin.cases px (fun _ => qx))))
  have eq : V = u := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zv
      obtain_dep ⟨i,ij,a,ak,b,bk,tag,ia,ib⟩ := (read z).mp ((spec z).mp zv).2
      obtain_dep ⟨w,pair,wu⟩ := (localCut i ((tr i).mp ij).1 a ak b bk ia ib).mp ij
      exact I.unique pair tag ▸ wu
    intro zu
    obtain_dep ⟨a,ak,b,bk,tag⟩ := binary z zu
    obtain_dep ⟨i,ik,ia,ib⟩ := hit a ak b bk
    have ij := (localCut i ik a ak b bk ia ib).mpr ⟨z,tag,zu⟩
    exact (spec z).mpr ⟨(sq z).mpr ⟨a,ak,b,bk,tag⟩,
      (read z).mpr ⟨i,ij,a,ak,b,bk,tag,ia,ib⟩⟩
  exact eq ▸ vx

end YesMetaZFC.SetTheory.InnerModel
