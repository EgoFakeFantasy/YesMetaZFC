import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderNoInterval

/-! # 后继基数窗的三路比较没有中间层

用临界点以下逐个存在、但不能共用一个界的编号，证明 H 自己的末盘、
长超幂目标的末盘、以及从后继起算时 H 的像三者相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 在已由三路比较排出 A≤B<P 后，A=B=i(H) 是结论而非假定。 -/
theoremₛ Dj_iterate_d.no_interval_l
    {ω κ v X W δ H T m V θ A G B N J U P R F a}
    (hw : M.IsOmega ω) (s : Dj_bounded_map_d H T m) (stage : Dj_stage_d κ X W)
    (vk : M.mem v κ) (kd : M.mem κ δ) (km : Rd_entry_d κ δ m) (vm : Rd_entry_d v v m)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X)
    (same : ∀ u, Ra_bounded_d κ u → (M.mem u H ↔ M.mem u X))
    (number : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v)
    (h : Dj_iterate_d k δ H V θ θ A G) (u' : Dj_iterate_d k δ J U θ θ P R)
    (gu : M.MemberSubset U J) (hh : Ja_value_d U a H) (oa : M.IsOrdinal a)
    (step : Ja_step_d U H J) (cp : Ra_cut_d F P R)
    (ab : Dj_initial_d A G B N) (bp : Dj_initial_d B N P R) (lt : M.mem B P) :
    A = B ∧ ∃ i b c, Dj_shift_d Z δ δ J U θ P R i ∧ Rd_entry_d H A i ∧
      M.IsOrdinal b ∧ M.SuccessorOf c b ∧ Ja_value_d F b A ∧ Ja_step_d F A P ∧ Ja_value_d F c P := by
  have dst := u'.stage_l
  obtain_dep ⟨i, H', b, c, shift, hi, ob, bc, lb, next, lp, upper⟩ :=
    u'.predecessor_l Z hw gu hh oa step cp
  obtain_dep ⟨_, _, _, _, _, _, _, _, suc, rec, _⟩ := u'
  have hist := (dj_history0_iff_l k).mp rec
  obtainₛ z, zero := ⟪∅[M]⟫
  obtain_dep ⟨_, _, so⟩ := hist.root_at_l ⟨θ, suc.predecessor_mem⟩ zero
  have src := (hist.stages _ _ _ _ _ _ so).1
  have tr := ja_value_trans_l K lp
  have rp : M.MemberSubset R P := fun t ht => (cp.1 t ht).1
  obtain_dep ⟨d, e, od, _, de, ld, le, _⟩ := ab
  obtain_dep ⟨f, _, of', _, _, lf, _, cb⟩ := bp
  have bf := ja_value_congr_l K of' lf fun t ht =>
    (show M.mem t R ↔ M.mem t F from ⟨fun ht' => (cp.1 t ht').2, cp.2 t (tr B lt t ht)⟩)
  have bh := upper f B of' bf lt
  have sub := ja_value_mono_l K de ld le
  have af := ja_value_congr_l K od ld fun t ht =>
    (show M.mem t N ↔ M.mem t F from
      ⟨fun ht' => (cp.1 t (cb.1 t ht').2).2,
        fun ht' => cb.2 t (sub t ht)
          (cp.2 t (tr B lt t (sub t ht)) ht')⟩)
  have eq : A = H' := by
    rcases KP.ordinal_trichotomy_l k od ob with rfl | db | bd
    · exact ja_value_unique_l K af lb
    · have listed := h.numbering_in_image_l Z src.limit_l vk kd same number
      exact (shift.no_image_numbering_panel_l Z s stage vk kd km vm low src dst gu rp hi
        (ja_value_mem_l K db af lb) listed).elim
    · exact (KP.mem_irrefl_d k H' (bh H' (sub H' (ja_value_mem_l K bd lb af)))).elim
  have eq' := Z.1.eq_of_same_members A B (fun t => ⟨sub t, fun ht => eq.symm ▸ bh t ht⟩)
  subst H'
  exact ⟨eq', i, b, c, shift, hi, ob, bc, lb, next, lp⟩

end YesMetaZFC.SetTheory.InnerModel
