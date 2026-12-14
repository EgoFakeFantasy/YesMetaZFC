import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaDecode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaUniform
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure

/-! # 同一长超幂上的 Σ₁ 真值传递

带谓词的有界测试用首槽计入谓词本身；全部坐标成立的 Σ₁ 式用代表选出见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include lx real choice main sv

/-- 带谓词测试在同一实际种子的一个坐标处正确。 -/
theoremₛ Dj_real_d.pred_row_l {n} {φ : Formula 1 n} (hp : Pr_delta_d φ) (cp : φ.FreeClosed)
    {ξ} (xd : M.mem ξ δ) (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    (η : Env P n) (rep : ∀ r, Dj_realize_d F (h r) ξ (η.bound r).val) :
    ∃ i, M.mem i κ ∧ ∀ ρ : Env N n, (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) := by
  obtain ⟨p,hp',cp',test⟩ := dj_predicate_delta_l k hp cp
  obtain_dep ⟨g,gg,con,_⟩ := ((main.2 _ _).mp sv).2
  have hit := real.los_l Z choice hp' cp' ξ xd (Fin.cases g h) (Fin.cases gg hg)
    ((pr_env_l I (hs := dst) η).push S) (Fin.cases (real.const_at_l Z main xd gg con sv) rep)
  obtain_dep ⟨i,ik,read⟩ := real.realize_l Z (real.principal_l Z xd) hit
  refine ⟨i,ik,fun ρ values => ?_⟩
  let σ := (pr_env_l I (hs := src) ρ).push R
  exact (test src (ja_value_trans_l K lx) ρ).symm.trans
    ((Formula.closed_env_l _ cp' (ρ := σ) (η := ⟨σ.bound,fun _ => i⟩) rfl).trans
      ((read σ.bound (Fin.cases (con i ik) values)).trans (test dst (real.trans_l Z) η)))

include hw oa pool sub in
/-- 不用集合收集把各行见证装进原层：直接选择内部程序的图。 -/
theoremₛ Dj_real_d.sigma_total_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    {ξ} (xd : M.mem ξ δ) (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    (η : Env P n) (rep : ∀ r, Dj_realize_d F (h r) ξ (η.bound r).val)
    (all : ∀ i, M.mem i κ → ∃ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ Formula.satisfies ρ φ) :
    Formula.satisfies η φ := by
  induction hp with
  | bounded d =>
    obtain_dep ⟨i,ik,read⟩ := real.pred_row_l Z lx src choice main sv dst d cp xd h hg η rep
    obtain ⟨ρ,values,sat⟩ := all i ik
    exact (read ρ values).mp sat
  | existsE hp ih =>
    obtain_dep ⟨g,gg,wit⟩ := pool.uniform_l Z hw oa lx src sub h hg hp cp (fun i ik => by
      obtain ⟨ρ,values,sat⟩ := all i ik
      exact ⟨ρ,values,(Formula.satisfies_exists_iff ..).mp sat⟩)
    obtain_dep ⟨u,ut,gu⟩ := real.value_l Z ⟨g,ξ,gg,xd⟩
    exact (Formula.satisfies_exists_iff ..).mpr
      ⟨⟨u,ut⟩,ih cp (Fin.cases g h) (Fin.cases gg hg) (η.push ⟨u,ut⟩)
        (Fin.cases gu rep) wit⟩

end YesMetaZFC.SetTheory.InnerModel
