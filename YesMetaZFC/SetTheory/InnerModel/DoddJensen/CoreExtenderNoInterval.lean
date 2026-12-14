import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPredecessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSuccessorPredecessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 两个不同起点的移位排除前驱像中的小编号容器

不能把 i(H) 认作 H 自己的迭代。不过，假如单个 D∈i(H) 已收齐
全部短编号，在 J→P 上有界地反射到 H 后便与长超幂的 κ 码回读矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable {κ v X W δ H T m J U θ P R i H' : M.Domain}

/-- 反射的是「有一个界」而非逐项反射一列外部选出的见证。 -/
theoremₛ Dj_shift_d.no_image_numbering_panel_l
    (s : Dj_bounded_map_d H T m) (stage : Dj_stage_d κ X W)
    (vk : M.mem v κ) (kd : M.mem κ δ) (km : Rd_entry_d κ δ m) (vm : Rd_entry_d v v m)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X)
    (j : Dj_shift_d Z δ δ J U θ P R i)
    (src : Dj_stage_d δ J U) (dst : Dj_stage_d θ P R)
    (gu : M.MemberSubset U J) (rp : M.MemberSubset R P)
    (hi : Rd_entry_d H H' i) {D} (dh : M.mem D H')
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f D ∧ M.IsSetInjectionFromTo I f ξ v) : False := by
  obtain_dep ⟨_, _, _, _, sj, sp, e⟩ := j.elementary_l Z src dst gu rp
  obtain_dep ⟨_, _, lj⟩ := src.level
  obtain_dep ⟨_, _, lp⟩ := dst.level
  have tj := ja_value_trans_l K lj
  have tp := ja_value_trans_l K lp
  let φ : Formula 1 3 := Formula.existsMem .newest (Formula.forallMem (.bound 2)
    (Formula.existsMem (.bound 1) (co_inj0_m (.bound 1) (.bound 5) .newest)))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔
      ∃ E, M.mem E a ∧ ∀ ξ, M.mem ξ b → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f ξ c := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      co_inj0_sat_l Z.1, co_inj0_iff_l k]
    rfl
  have keep := j.2.2.2.2.2
  have tr := (e.s0_l I).base_l I k sj sp tj tp (p := φ)
    (.existsMem _ (.forallMem _ (.existsMem _ (co_inj0_delta_l ..))))
    (by simp -implicitDefEqProofs [φ]) (ρ H κ v) (ρ H' κ v)
    (Fin.cases hi (Fin.cases (keep κ kd) (fun _ => keep v (src.ordinal.transitive κ kd v vk))))
  obtain_dep ⟨E, eh, listed⟩ := (sat H κ v).mp (tr.mpr ((sat H' κ v).mpr ⟨D, dh, num⟩))
  exact s.no_numbering_panel_l Z stage vk kd km vm low eh listed

/-- κ<δ 使原层与 δ 临界迭代对每个短编号图都保持一致。
    对 κ 自身并未假定有同一张图可用。 -/
theoremₛ Dj_iterate_d.numbering_in_image_l {V G A}
    (h : Dj_iterate_d k δ H V θ θ A G)
    (lim : M.IsLimitOrdinal δ) (vk : M.mem v κ) (kd : M.mem κ δ)
    (same : ∀ u, Ra_bounded_d κ u → (M.mem u H ↔ M.mem u X))
    (number : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v) :
    ∀ ξ, M.mem ξ κ → ∃ f, M.mem f A ∧ M.IsSetInjectionFromTo I f ξ v := by
  obtain_dep ⟨C, rank⟩ := ZF.v_exists_l I Z lim.1
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have kv := ZF.v_ordinal_mem_l I Z rank kd
  have qv := ZF.v_product_mem_l I Z rank lim kv kv sq
  have ok := lim.1.mem kd
  intro ξ ξk
  obtain_dep ⟨f, fx, inj⟩ := number ξ ξk
  have fq : M.MemberSubset f Q := by
    intro p pf
    obtain_dep ⟨x, xx, y, yv, pair⟩ := (fn0_of_function_l k inj.1).1 p pf
    exact (sq p).mpr ⟨x, ok.transitive ξ ξk x xx, y, ok.transitive v vk y yv, pair⟩
  have fh := (same f ((ra_bounded_iff_l sq).mpr (.inr fq))).mpr fx
  exact ⟨f, (h.low_rank_l Z (.inr rfl) rank f (v_subset_mem_l I rank qv fq)).mp fh, inj⟩

end YesMetaZFC.SetTheory.InnerModel
