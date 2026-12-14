import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOperation

/-! # 第二语言的壳仍由内部 ω 步产生 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ Ra_sw_hull_d.window_run_l (Z : M.Models ZF) {ω A P β C L T H}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ord : Ra_order_value_d P β C L)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) :
    ∃ D G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D C ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω C ω G T H ∧
      Ra_sw_run_d (ZF.modelsKP Z) ω A C L T H := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨D,G,fn,read⟩ := dj_window_table_l Z A hw ob ord
  have sub : M.MemberSubset T C := fun x hx => h.2.1.1 x (h.1 x hx)
  obtain_dep ⟨U,Q,N,hU,hQ,zero,step,un,hull⟩ :=
    ZF.fc_hull_chain_l I Z hw (T := ω) fn sub
  have eq : N = H := Z.1.eq_of_same_members N H fun x =>
    ⟨hull.2.2.2 H h.1 ((ra_sw_table_closed_l Z hw read h.2.1.1).mpr h.2.1) x,
      h.2.2 N hull.1 ((ra_sw_table_closed_l Z hw read hull.2.1).mp hull.2.2.1) x⟩
  subst N
  refine ⟨D,G,fn,hull,U,Q,hQ,zero,?_,un⟩
  intro i j B E ij ib je y ye
  exact ((step i j B E ij ib je y).mp ye).imp id
    (ra_sw_table_value_l Z hw read ((hU B).mp (hQ.output_mem_of_pairMember ib))).mp

end YesMetaZFC.SetTheory.InnerModel
