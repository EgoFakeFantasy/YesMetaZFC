import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseShift
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRestriction

/-! # 共尾移位保持最后一个 Jensen 后继

在源的内部自然数上递归搬运微步。无需把整个内部 ω 序列放进源模型，
也不要求目标层中的每个函数都从较小的源初段迭代得到。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 源末层的宏后继沿共尾的 Σ₁ 图仍是其前驱的真实像的宏后继。 -/
theoremₛ Spred_s1_emb_d.successor_image_l {ω U J R P i H H'}
    (hw : M.IsOmega ω) (hx : Ra_level_d U J) (hy : Ra_level_d R P)
    (s : Spred_s1_emb_d I J U P R i) (co : Ra_cofinal_d P i)
    (hlevel : Ra_level_d U H) (step : Ja_step_d U H J) (hh' : Rd_entry_d H H' i) :
    Ra_level_d R H' ∧ Ja_step_d R H' P := by
  obtain_dep ⟨_, _, _, _, sx, sy, e⟩ := s
  obtain_dep ⟨a, oa, lx⟩ := hx
  obtain_dep ⟨b, ob, ly⟩ := hy
  have lv := (e.level_iff_l Z sx sy oa lx ob ly hh').mp hlevel
  obtain_dep ⟨_, _, hh⟩ := hlevel
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have cx := ja_value_closed_l K oa lx
  have cy := ja_value_closed_l K ob ly
  have th := ja_value_trans_l K hh
  have f := e.s0_l I
  have th' := (f.transitive_l I k sx sy tx ty hh').mp th
  obtain ⟨A, aa⟩ := ja_step_exists_l K R H'
  have ta := ja_step_trans_l K th' aa
  have spec := ja_step_spec_l K aa
  obtain_dep ⟨_, G, fn, zero, succ, inside, _, union⟩ := ja_step_finite_l Z hw th step
  have lifted n V (nv : Rd_entry_d n V G) W (vw : Rd_entry_d V W i) : M.mem W A := by
    apply hw.induction (fun d => ∀ D E, Rd_entry_d d D G → Rd_entry_d D E i → M.mem E A)
      ?_ ?_ ?_ n (fn.input_mem_of_pairMember nv) V W nv vw
    · obtainₛ S, hs := ⟪d ∈ ω | ∀ D E, rd_entry0_sat_l(d, D, G) → rd_entry0_sat_l(D, E, i) → E ∈ A⟫
      exact ⟨S, hs⟩
    · intro r empty D E rd de
      obtain rfl := fn.1.2 r H D (zero r empty) rd
      exact f.inject.1.1.2 H H' E hh' de ▸ spec.2.2
    · intro d dw ih c next V' W' cv vw'
      obtain_dep ⟨D, _, bd⟩ := fn.2.2 d dw
      obtain_dep ⟨E, _, de⟩ := f.inject.1.2.2 D (inside d D bd).1
      have td := (inside d D bd).2
      have te := (f.transitive_l I k sx sy tx ty de).mp td
      exact ra_micro_closed_l k spec.1 (ih D E bd de) te
        (f.micro_l I k sx sy tx ty cx td de vw' (succ d c D V' next bd cv))
  have pa : M.MemberSubset P A := by
    intro y yp
    obtain_dep ⟨x, z, xz, yz⟩ := co y yp
    obtain_dep ⟨n, V, nv, xv⟩ := (union x).mp (f.inject.1.input_mem_of_pairMember xz)
    obtain_dep ⟨W, _, vw⟩ := f.inject.1.2.2 V (inside n V nv).1
    have za := ta W (lifted n V nv W vw) z ((f.mem_l k sx sy xz vw).mp xv)
    exact ta z za y yz
  have hp := f.inject.1.output_mem_of_pairMember hh'
  have ap := ja_step_le_l K (ty _ hp) hp cy aa
  have same : A = P := Z.1.eq_of_same_members A P (fun y => ⟨ap y, pa y⟩)
  exact ⟨lv, same ▸ aa⟩

/-- 用实际迭代的共尾图给出目标末层的前驱。 -/
theoremₛ Dj_shift_d.successor_image_l {ω γ δ J U θ P R i H}
    (hw : M.IsOmega ω) (src : Dj_stage_d δ J U) (dst : Dj_stage_d θ P R)
    (gu : M.MemberSubset U J) (rp : M.MemberSubset R P)
    (s : Dj_shift_d Z γ δ J U θ P R i)
    (hlevel : Ra_level_d U H) (step : Ja_step_d U H J) :
    ∃ H', Rd_entry_d H H' i ∧ Ra_level_d R H' ∧ Ja_step_d R H' P := by
  have f := (ra_fin_map_iff_l k).mp s.1
  obtain_dep ⟨H', _, hh'⟩ := f.inject.1.2.2 H (ja_step_spec_l K step).2.2
  exact ⟨H', hh', (s.elementary_l Z src dst gu rp).successor_image_l Z hw src.level dst.level
    s.2.1 hlevel step hh'⟩

end YesMetaZFC.SetTheory.InnerModel
