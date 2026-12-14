import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaGeneration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingWide
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 首次遗漏前驱的第一投影与截面回收

在长超幂不能给出由低序数和单参数生成的前驱时，首投影至少为 η。
这里使用实际内部程序，不限制原模型的 ω。回收的是原 Jη 层中的集合，
不是仅在背景中定义的谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ η a R X Y L c E : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section Gap
variable (hw : M.IsOmega ω) (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L a X Y) (src : Spred_d I c X R E)
  (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
include hw ke wk le rel gap src no

/-- 投影低于 η 的情形要求的只是一个失败截面；没有使用标准参数自固定。 -/
theoremₛ Ra_first_gap_d.projectum_floor_l {ρ} (proj : Ra_pr1_d k ω c X ρ) :
    M.MemberSubset η ρ := by
  rcases KP.ordinal_trichotomy_l k proj.1 le.1 with eq | lt | gt
  · exact fun _ h => eq.symm ▸ h
  · exfalso
    obtain_dep ⟨W,miss,query⟩ := proj.2.1
    obtain_dep ⟨m,max⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 le.1 ke lt
    obtain_dep ⟨s,se,ms⟩ := le.2.2 m (max.mem ke lt)
    have os := le.1.mem se
    have ks : M.mem κ s := max.left_mem_or_eq.elim (os.transitive m ms κ) (fun eq => eq.symm ▸ ms)
    have bs : M.mem ρ s := max.right_mem_or_eq.elim (os.transitive m ms ρ) (fun eq => eq.symm ▸ ms)
    have sub := os.transitive κ ks
    have pred p (pr : M.mem p R) : ∃ i, M.mem i κ ∧ ∃ j, M.mem j κ ∧ KPair_d M p i j := by
      obtain_dep ⟨i,j,pair⟩ := rel.1 p pr
      have ij := rel.2 i j ⟨p,pair,pr⟩
      exact ⟨i,ij.1,j,ij.2,pair⟩
    have sx x (xs : M.mem x s) :=
      ja_value_ordinals_l K gap.ordinal gap.level x (gap.above x (le.1.transitive _ se _ xs))
    obtain_dep ⟨p,gen⟩ := dj_sigma_generated_l Z hw gap.ordinal gap.level pred src os sx
      (fun i iw => sub i (wk i iw)) sub bs miss query
    exact no s se p gen
  · exact proj.1.transitive η gt

/-- 每一低截面的真实 Σ₁ 见证集都属于早期层 L，包括非标准长参数列。 -/
theoremₛ Ra_first_gap_d.sigma_return_l {β a₀ n F r b s u i}
    (be : M.mem β η) (ha : Ss1_formula_d I ω a₀ n F r)
    (bw : M.mem b ω) (fn : M.IsSetFunctionFromTo I s b X)
    (ux : M.mem u X) (iw : M.mem i ω) :
    ∃ D, M.mem D L ∧ ∀ x, M.mem x D ↔ M.mem x β ∧ Ssk_wit_d I ω c X u a₀ i s x := by
  obtain_dep ⟨ρ,proj,_⟩ := ra_pr1_exists_l Z hw src (ja_value_trans_l K gap.level)
  have er := gap.projectum_floor_l Z hw ke wk le rel src no proj
  obtain_dep ⟨D,dx,read⟩ := proj.separation_l Z (er _ be) ha bw fn ux iw
  exact ⟨D,gap.old be dx (.inl fun x h => ((read x).mp h).1),read⟩

/-- 原生程序的回收也可直接用于带谓词的有界矩阵加有限个存在量词。 -/
theoremₛ Ra_first_gap_d.sigma_formula_l {β} (be : M.mem β η) {n : Nat} {φ : Formula 1 (n+1)}
    (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n) :
    ∃ D, M.mem D L ∧ M.MemberSubset D β ∧
      ∀ x : {y // M.mem y X}, M.mem x.val β → (M.mem x.val D ↔ Formula.satisfies (ξ.push x) φ) := by
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain_dep ⟨a₀,l,F,r,i,b,s,form,iw,bw,fn,run⟩ := pr_s1_query_l Z hw src
    (ja_value_trans_l K gap.level) (fun _ h => h) ux hp cp ξ (fun j => (ξ.bound j).property)
  obtain_dep ⟨D,dl,read⟩ := gap.sigma_return_l Z hw ke wk le rel src no be form bw fn ux iw
  exact ⟨D,dl,fun x dx => ((read x).mp dx).1,
    fun x xb => (read x.val).trans ((and_iff_right xb).trans (run x))⟩

end Gap

end YesMetaZFC.SetTheory.InnerModel
