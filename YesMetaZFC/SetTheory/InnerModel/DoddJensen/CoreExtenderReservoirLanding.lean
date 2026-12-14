import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirAgreement

/-! # 整层长超幂的二元低部

将二坐标合码后，在常值图的源中对同一个有界容器同时收集全部截面。
转到目标后允许切片参数不是常值图的像。再将截面作为一元低码读回指标
目标层，在该层内解码；既无须假设坍塌层已可迭代，也不假设完整原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H G X δ Y j T F m : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_frame_d
variable (s : Dj_frame_d k κ H δ T m)
include s

/-- 对同一对参数同时取源、目标的初等运算值。 -/
theoremₛ reservoir_operation_l {a b a' b'} (r : Rd_sym) (aa : Rd_entry_d a a' m)
    (bb : Rd_entry_d b b' m) : ∃ u v, Rd_entry_d u v m ∧ Rd_fun_d r a' b' a' v := by
  have f := s.inject.1
  have ah := f.input_mem_of_pairMember aa
  obtain_dep ⟨u,uh,eval⟩ := s.closed.exists_l k r ah (f.input_mem_of_pairMember bb) ah
  obtain_dep ⟨v,_,uv⟩ := f.2.2 u uh
  let φ := rd_graph_m r (.newest : Term 3) (.bound 1) .newest (.bound 2)
  let ρ (x y z : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)),fun _ => x⟩
  have law x y z : Formula.satisfies (ρ x y z) φ ↔ Rd_fun_d r x y x z := rd_graph_sat_l k ..
  have test := s.delta (p := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ a b u) (ρ a' b' v) (Fin.cases aa (Fin.cases bb (fun _ => uv)))
  exact ⟨u,v,uv,(law a' b' v).mp (test.mp ((law a b u).mpr eval))⟩

/-- 参数 u 只要求是像 B' 的元素，无须有 m 原像。 -/
theoremₛ reservoir_cut_l {p q P Q B B' u} (tt : M.TransitiveSet T)
    (pp : Rd_entry_d p P m) (qq : Rd_entry_d q Q m)
    (bb : Rd_entry_d B B' m) (ub : M.mem u B') :
    ∃ D, M.mem D T ∧ M.MemberSubset D δ ∧ ∀ t, M.mem t δ →
      (M.mem t D ↔ ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
        Rd_entry_d t a P ∧ Rd_entry_d t b Q ∧ Rd_entry_d a b u) := by
  obtain_dep ⟨A,A',aa,prod⟩ := s.reservoir_operation_l Z .prod s.move bb
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
            (.conj (rd_entry0_m (.bound 3) .newest (.bound 8))
              (rd_entry0_m (.bound 1) .newest (.bound 2))))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj
        (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))) }
  let ρ (i z f g : M.Domain) : Env M 4 :=
    ⟨Fin.cases i (Fin.cases z (Fin.cases f (fun _ => g))),fun _ => i⟩
  have law z : φ.denote (ρ δ B' P Q) z ↔
      ∃ i, M.mem i δ ∧ ∃ x, M.mem x B' ∧ KPair_d M z i x ∧
      ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
        Rd_entry_d i a P ∧ Rd_entry_d i b Q ∧ Rd_entry_d a b x := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨E,E',ee,_,spec⟩ := s.separate_l Z aa φ (ρ κ B p q) (ρ δ B' P Q)
    (Fin.cases s.move (Fin.cases bb (Fin.cases pp (fun _ => qq))))
  obtain_dep ⟨C,C',cc,fibres⟩ := s.reservoir_operation_l Z .fibers ee bb
  obtain_dep ⟨D,cut⟩ := rd_fiber_exists_l k E' u
  have dt := tt C' (s.inject.1.output_mem_of_pairMember cc) D ((fibres D).mpr ⟨u,ub,cut⟩)
  have read t (td : M.mem t D) := (cut t).mp td
  refine ⟨D,dt,?_,?_⟩
  · intro t td
    obtain_dep ⟨z,tag,ze⟩ := read t td
    obtain_dep ⟨_,_,id,_,pair⟩ := (prod z).mp ((spec z).mp ze).1
    exact (kpair_injective_l M pair tag).1 ▸ id
  intro t ht
  constructor
  · intro td
    obtain_dep ⟨z,tag,ze⟩ := read t td
    obtain_dep ⟨i,_,x,_,pair,rest⟩ := (law z).mp ((spec z).mp ze).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
    exact rest
  intro rest
  obtain_dep ⟨z,tag⟩ := I.total t u
  exact (cut t).mpr ⟨z,tag,(spec z).mpr ⟨(prod z).mpr ⟨t,u,ht,ub,tag⟩,
    (law z).mpr ⟨t,ht,u,ub,tag,rest⟩⟩⟩

/-- 两个固定图的联合满射性可推至全部目标坐标。 -/
theoremₛ reservoir_pair_l {p q P Q} (pp : Rd_entry_d p P m) (qq : Rd_entry_d q Q m)
    (hit : ∀ i, M.mem i κ → ∀ j, M.mem j κ → ∃ t, M.mem t κ ∧ Rd_entry_d t i p ∧ Rd_entry_d t j q) :
    ∀ i, M.mem i δ → ∀ j, M.mem j δ → ∃ t, M.mem t δ ∧ Rd_entry_d t i P ∧ Rd_entry_d t j Q := by
  let φ : Formula 1 3 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (Formula.existsMem (.bound 2) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 5)))))
  let ρ (d u v : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases u (fun _ => v)), fun _ => d⟩
  have read d u v : Formula.satisfies (ρ d u v) φ ↔
      ∀ i, M.mem i d → ∀ m, M.mem m d → ∃ t, M.mem t d ∧ Rd_entry_d t i u ∧ Rd_entry_d t m v := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have test := s.delta (p := φ) (.forallMem _ (.forallMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (ρ κ p q) (ρ δ P Q) (Fin.cases s.move (Fin.cases pp (fun _ => qq)))
  exact (read δ P Q).mp (test.mp ((read κ p q).mpr hit))

end Dj_frame_d

namespace Dj_real_d
variable (s : Dj_real_d k κ X δ δ Y j H G T F) (pool : Dj_pool_d H κ H G)
  (od : M.IsOrdinal δ) (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
  (main : Dj_principal_d κ δ H G T F m) (choice : Dj_choice_d κ X G)
include s pool od low main choice

/-- 整层坍塌不在指标层之外增加任何 δ 有界码，包括任意二元关系。 -/
theoremₛ reservoir_bounded_l {ω} (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (host : Dj_host_d δ Y) :
    ∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u Y := by
  intro u ut bound
  have land {x} (xt : M.mem x T) := s.reservoir_landing_l Z pool lk.1 od low (host.trans_l Z) (host.closed_l Z) xt
  rcases bound with unary | binary
  · exact land ut unary
  obtain_dep ⟨_,_,oa,l⟩ := pool.1.2
  obtain_dep ⟨p,q,ph,qh,fp,fq,hit⟩ := ja_coordinates_l Z hw oa l lk pool.1.1
  obtain_dep ⟨P,py,pp⟩ := s.inject.1.2.2 p (low ph (.inr fp.1))
  obtain_dep ⟨Q,qy,qq⟩ := s.inject.1.2.2 q (low qh (.inr fq.1))
  have fp' := s.function_l Z pp fp
  have fq' := s.function_l Z qq fq
  have codes := s.reservoir_pair_l Z pp qq hit
  have fr := s.reservoir_frame_l Z pool main lk.1 od low choice
  have mp := s.reservoir_agree_l Z pool lk.1 od low main choice ph (.inr fp.1) pp
  have mq := s.reservoir_agree_l Z pool lk.1 od low main choice qh (.inr fq.1) qq
  obtain_dep ⟨_,_,_,_,_,bb,ub⟩ := s.reservoir_cofinal_l Z pool main u ut
  obtain_dep ⟨D,dt,dd,cut⟩ := fr.reservoir_cut_l Z (s.trans_l Z) mp mq bb ub
  have dy := land dt dd
  obtain_dep ⟨E,ey,sq⟩ := ja_prod_l k (host.closed_l Z) host.1 host.1
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (Formula.existsMem (.bound 4) (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 6))
          (rd_entry0_m (.bound 2) .newest (.bound 7))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj
      (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 4 := ⟨Fin.cases D (Fin.cases δ (Fin.cases P (fun _ => Q))),fun _ => D⟩
  have read z : φ.denote ρ z ↔ ∃ i, M.mem i D ∧ ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
      KPair_d M z a b ∧ Rd_entry_d i a P ∧ Rd_entry_d i b Q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨_,_,oy,ly⟩ := host.2
  obtain_dep ⟨V,vy,spec⟩ := ja_separation_l Z oy ly ey φ ρ
    (Fin.cases dy (Fin.cases host.1 (Fin.cases py (fun _ => qy))))
  have eq : V = u := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zv
      obtain_dep ⟨i,id,a,ad,b,bd,tag,ia,ib⟩ := (read z).mp ((spec z).mp zv).2
      have ik := dd i id
      obtain_dep ⟨a',ad',b',bd',ia',ib',abu⟩ := (cut i ik).mp id
      obtain rfl := fp'.2.2 i ik a ad a' ad' ia ia'
      obtain rfl := fq'.2.2 i ik b bd b' bd' ib ib'
      obtain_dep ⟨w,pair,wu⟩ := abu
      exact I.unique pair tag ▸ wu
    intro zu
    obtain_dep ⟨a,ad,b,bd,tag⟩ := binary z zu
    obtain_dep ⟨i,ik,ia,ib⟩ := codes a ad b bd
    have id := (cut i ik).mpr ⟨a,ad,b,bd,ia,ib,z,tag,zu⟩
    exact (spec z).mpr ⟨(sq z).mpr ⟨a,ad,b,bd,tag⟩,
      (read z).mpr ⟨i,id,a,ad,b,bd,tag,ia,ib⟩⟩
  exact eq ▸ vy

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
