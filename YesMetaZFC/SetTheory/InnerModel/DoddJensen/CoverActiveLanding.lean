import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveCode

/-! # 活跃长幂对目标全部 δ、δ² 码的回收

每一元码从比较矩阵中按支持取列，二元码借两张在指标图和主图中
相同的坐标函数读回。没有要求长幂的某个常值容器包含原关系。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j H G r T F m c A W N : M.Domain}
    {Φ : List Lr_formula}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c H W N}

theoremₛ Dj_color_table_d.active_bounded_l
    (tab : Dj_color_table_d k ω κ A X δ Y r src G T F m)
    (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ) (od : M.IsOrdinal δ)
    (base : Dj_host_d κ H) (dst : Dj_host_d δ T) (host : Dj_host_d δ Y)
    (low : ∀ x, M.mem x H → Ra_bounded_d κ x → M.mem x X)
    (agree : ∀ u v, M.mem u H → Ra_bounded_d κ u → Rd_entry_d u v r → Rd_entry_d u v m) :
    ∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u Y := by
  intro u ut bound
  have s := tab.real
  have land {x} (xt : M.mem x T) (xd : M.MemberSubset x δ) : M.mem x Y := by
    obtain_dep ⟨R,S,a,rs,ad,col⟩ := tab.active_column_l Z base.1 lk.1 od xt xd
    have sy := s.inject.1.output_mem_of_pairMember rs
    exact host.closed_l Z .fiber S a S sy (host.trans_l Z _ host.1 _ ad) sy x col
  rcases bound with unary | binary
  · exact land ut unary
  obtain_dep ⟨p,q,P,Q,D,pp,qq,hit,fp',fq',dt,dd,cut⟩ :=
    tab.active_code_l Z hw lk base dst low agree ut
  have py := s.inject.1.output_mem_of_pairMember pp
  have qy := s.inject.1.output_mem_of_pairMember qq
  have codes := s.reservoir_pair_l Z pp qq hit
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

end YesMetaZFC.SetTheory.InnerModel
