import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirIndex

/-! # 原指标图与整层坍塌图在 κ² 上的相容性

将两个恒等代表投到同一实际坐标，比较逐点关系矩阵和三参数的
有界 Łoś 真值。反向用一个列截面把目标中的任意 δ 子集送回原目标层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H G X δ Y j T F m : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_frame_d
variable (s : Dj_frame_d k κ X δ Y j)
include s

/-- 二元关系在指标层和目标层都能取为真方块子集。 -/
theoremₛ square_bound_l {R S} (rs : Rd_entry_d R S j)
    (bound : ∀ p, M.mem p R → ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M p i t) :
    ∀ p, M.mem p S → ∃ i, M.mem i δ ∧ ∃ t, M.mem t δ ∧ KPair_d M p i t := by
  let φ : Formula 1 2 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 3) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let ρ (A B : M.Domain) : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => A⟩
  have sat A B : Formula.satisfies (ρ A B) φ ↔
      ∀ p, M.mem p A → ∃ i, M.mem i B ∧ ∃ t, M.mem t B ∧ KPair_d M p i t := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
    rfl
  have eq := s.delta (p := φ) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (by simp -implicitDefEqProofs [φ]) (ρ R κ) (ρ S δ) (Fin.cases rs (fun _ => s.move))
  exact (sat S δ).mp (eq.mp ((sat R κ).mpr bound))

theoremₛ square_matrix_l {P} (mat : Dj_matrix_in_d κ X P) :
    ∃ R S, Rd_entry_d R S j ∧ (∀ i t, Rd_entry_d i t S → M.mem i δ) ∧
      ∀ i, M.mem i κ → ∀ t, M.mem t κ → (Rd_entry_d i t R ↔ P i t) := by
  obtain_dep ⟨B,bx,read⟩ := mat
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have law p : φ.denote ρ p ↔ ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M p i t := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨R,rx,sep⟩ := s.sep bx φ ρ (fun _ => s.inject.1.input_mem_of_pairMember s.move)
  obtain_dep ⟨S,_,rs⟩ := s.inject.1.2.2 R rx
  have hi := s.square_bound_l Z rs (fun p pr => (law p).mp ((sep p).mp pr).2)
  refine ⟨R,S,rs,?_,?_⟩
  · rintro i t ⟨p,tag,ps⟩
    obtain_dep ⟨_,id,_,_,pair⟩ := hi p ps
    exact (kpair_injective_l M pair tag).1 ▸ id
  intro i ik t tk
  exact Iff.trans ⟨fun ⟨p,tag,pr⟩ => ⟨p,tag,((sep p).mp pr).1⟩,
    fun ⟨p,tag,pb⟩ => ⟨p,tag,(sep p).mpr ⟨pb,(law p).mpr ⟨i,ik,t,tk,tag⟩⟩⟩⟩ (read i ik t tk)

end Dj_frame_d

namespace Dj_real_d
variable (s : Dj_real_d k κ X δ δ Y j H G T F) (pool : Dj_pool_d H κ H G)
  (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
  (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
include s pool ok od low

/-- 每个 δ 子集在原目标层 Y 内有确切列原像。 -/
theoremₛ reservoir_landing_l (ty : M.TransitiveSet Y) (cl : Rd_closed_d Y)
    {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) : M.mem u Y := by
  obtain_dep ⟨x,xu⟩ := s.onto_l Z ut
  obtain_dep ⟨g,gg,_,coords⟩ := s.reservoir_ids_l Z pool ok od low
  obtain_dep ⟨R,S,rs,high,read⟩ := s.square_matrix_l Z (s.member _ _ gg x.member)
  have sy := s.inject.1.output_mem_of_pairMember rs
  have xy := ty δ (s.inject.1.output_mem_of_pairMember s.move) x.pt x.index
  apply cl .fiber S x.pt S sy xy sy u
  intro ξ
  by_cases xd : M.mem ξ δ
  · apply s.matrix_l Z (x := ⟨g,ξ,gg,xd⟩) (coords ξ xd) xu rs
    intro l i b a lb ia
    have fg := s.functions _ gg
    have fx := s.functions _ x.member
    exact (read l (fg.bound_l lb).1 i (fx.bound_l ia).1).trans (dj_apply_iff_l fg fx lb ia M.mem)
  · exact iff_of_false (fun hu => xd (ud ξ hu)) (fun hi => xd (high ξ x.pt hi))

variable (main : Dj_principal_d κ δ H G T F m) (choice : Dj_choice_d κ X G)
include main choice

/-- 对每一对坐标，两个坍塌求值与原关系成员检验一致。 -/
theoremₛ reservoir_read_l {R S V ξ η} (rs : Rd_entry_d R S j)
    (rv : Rd_entry_d R V m) (xd : M.mem ξ δ) (yd : M.mem η δ) :
    Rd_entry_d ξ η S ↔ Rd_entry_d ξ η V := by
  obtain_dep ⟨g,gg,id,coords⟩ := s.reservoir_ids_l Z pool ok od low
  let P (a b : M.Domain) := Rd_entry_d a b R
  let x : Dj_term_m G δ := ⟨g,ξ,gg,xd⟩
  let y : Dj_term_m G δ := ⟨g,η,gg,yd⟩
  have fg := s.functions _ gg
  have read i (ik : M.mem i κ) t (tk : M.mem t κ) : Rd_entry_d i t R ↔ Dj_apply_d g g P i t := by
    obtain_dep ⟨a,_,ia⟩ := fg.2.1 i ik
    obtain_dep ⟨b,_,tb⟩ := fg.2.1 t tk
    exact (dj_apply_iff_l fg fg ((id i a ia).symm ▸ ia : Rd_entry_d i i g)
      ((id t b tb).symm ▸ tb : Rd_entry_d t t g) P).symm
  have mat : Dj_matrix_in_d κ X (Dj_apply_d g g P) :=
    ⟨R,s.inject.1.input_mem_of_pairMember rs,read⟩
  have eq : x.test y κ j P ↔ Rd_entry_d ξ η S := s.read_l Z xd yd rs read
  obtain_dep ⟨ζ,p,q,zd,xp,yq⟩ := s.joint xd yd
  obtain_dep ⟨a,ag,cp,ax⟩ := s.reindex_l Z zd xd xp gg (coords ξ xd)
  obtain_dep ⟨b,bg,cq,by'⟩ := s.reindex_l Z zd yd yq gg (coords η yd)
  have hit := s.truth_l Z (x := x) (y := y) zd xp yq mat cp cq
  obtain_dep ⟨c,cg,con⟩ := pool.self_constant_l Z (main.1.bound_l rv).1
  have cv := s.const_at_l Z main zd cg con rv
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨Fin.cases ξ (Fin.cases η (fun _ => V)),fun _ => ξ⟩
  let f : Fin 3 → M.Domain := Fin.cases a (Fin.cases b (fun _ => c))
  have hd := s.los_l Z choice (φ := φ) (rd_entry0_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) ζ zd f (Fin.cases ag (Fin.cases bg (fun _ => cg))) ρ
    (Fin.cases ax (Fin.cases by' (fun _ => cv)))
  obtain_dep ⟨i,ik,yes,sat⟩ := s.realize_l Z (s.principal_l Z zd) (s.inter_l Z hit hd)
  obtain_dep ⟨u,_,iu⟩ := (s.functions _ ag).2.1 i ik
  obtain_dep ⟨v,_,iv⟩ := (s.functions _ bg).2.1 i ik
  have step := sat (Fin.cases u (Fin.cases v (fun _ => R)))
    (Fin.cases iu (Fin.cases iv (fun _ => con i ik)))
  simp only [φ,rd_entry0_sat_l Z.1] at step
  exact eq.symm.trans ((yes u v iu iv).symm.trans step)

/-- 对属于 H 的任意真实 κ² 关系，两图的值完全相同，而非仅在旧坐标上一致。 -/
theoremₛ reservoir_relation_l {R S} (rh : M.mem R H)
    (bound : ∀ p, M.mem p R → ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M p i t)
    (rs : Rd_entry_d R S j) : Rd_entry_d R S m := by
  have frame := s.reservoir_frame_l Z pool main ok od low choice
  obtain_dep ⟨V,_,rv⟩ := main.1.2.1 R rh
  have left := s.square_bound_l Z rs bound
  have right := frame.square_bound_l Z rv bound
  have eq : V = S := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pv
      obtain_dep ⟨i,id,t,td,tag⟩ := right p pv
      obtain_dep ⟨q,pair,qs⟩ := (s.reservoir_read_l Z pool ok od low main choice rs rv id td).mpr ⟨p,tag,pv⟩
      exact I.unique pair tag ▸ qs
    · intro ps
      obtain_dep ⟨i,id,t,td,tag⟩ := left p ps
      obtain_dep ⟨q,pair,qv⟩ := (s.reservoir_read_l Z pool ok od low main choice rs rv id td).mp ⟨p,tag,ps⟩
      exact I.unique pair tag ▸ qv
  exact eq ▸ rv

theoremₛ reservoir_agree_l {R S} (rh : M.mem R H)
    (bound : Ra_bounded_d κ R) (rs : Rd_entry_d R S j) : Rd_entry_d R S m := by
  rcases bound with unary | binary
  · exact s.reservoir_subset_l Z pool main ok od low rh unary rs
  exact s.reservoir_relation_l Z pool ok od low main choice rh binary rs

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
