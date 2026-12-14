import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveColumn
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundaryCode

/-! # 目标内的坐标分离

不要求 u 在某一常值容器的像中。目标自身的层结构给出实际的一元码；
多余位置不影响它在 δ 内和在 κ 内的两种读回。
-/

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

theoremₛ Dj_color_table_d.active_code_l
    (tab : Dj_color_table_d k ω κ A X δ Y r src G T F m)
    (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (base : Dj_host_d κ H) (dst : Dj_host_d δ T)
    (low : ∀ x, M.mem x H → Ra_bounded_d κ x → M.mem x X)
    (agree : ∀ u v, M.mem u H → Ra_bounded_d κ u → Rd_entry_d u v r → Rd_entry_d u v m)
    {u} (ut : M.mem u T) :
    ∃ p q P Q D,
      Rd_entry_d p P r ∧ Rd_entry_d q Q r ∧
      (∀ a, M.mem a κ → ∀ b, M.mem b κ → ∃ i, M.mem i κ ∧ Rd_entry_d i a p ∧ Rd_entry_d i b q) ∧
      Fn0_d δ δ P ∧ Fn0_d δ δ Q ∧ M.mem D T ∧ M.MemberSubset D δ ∧ ∀ i, M.mem i δ →
        (M.mem i D ↔ ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
          Rd_entry_d i a P ∧ Rd_entry_d i b Q ∧ Rd_entry_d a b u) := by
  have s := tab.real
  obtain_dep ⟨_,_,oa,l⟩ := base.2
  obtain_dep ⟨p,q,ph,qh,fp,fq,hit⟩ := ja_coordinates_l Z hw oa l lk base.1
  obtain_dep ⟨P,_,pp⟩ := s.inject.1.2.2 p (low _ ph (.inr fp.1))
  obtain_dep ⟨Q,_,qq⟩ := s.inject.1.2.2 q (low _ qh (.inr fq.1))
  have mp := agree p P ph (.inr fp.1) pp
  have mq := agree q Q qh (.inr fq.1) qq
  have h := tab.main
  have pt := (s.principal_inj_l Z h).1.output_mem_of_pairMember mp
  have qt := (s.principal_inj_l Z h).1.output_mem_of_pairMember mq
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 5))
          (rd_entry0_m (.bound 1) .newest (.bound 6)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) }
  let ρ : Env M 4 := ⟨Fin.cases δ (Fin.cases P (Fin.cases Q (fun _ => u))),fun _ => u⟩
  obtain_dep ⟨_,_,ot,lt⟩ := dst.2
  obtain_dep ⟨D,dt,sep⟩ := ja_separation_l Z ot lt dst.1 φ ρ
    (Fin.cases dst.1 (Fin.cases pt (Fin.cases qt (fun _ => ut))))
  refine ⟨p,q,P,Q,D,pp,qq,hit,s.function_l Z pp fp,s.function_l Z qq fq,dt,
    fun i hi => ((sep i).mp hi).1,?_⟩
  intro i id
  rw [sep i,and_iff_right id]
  simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l Z.1]
  rfl

end YesMetaZFC.SetTheory.InnerModel
