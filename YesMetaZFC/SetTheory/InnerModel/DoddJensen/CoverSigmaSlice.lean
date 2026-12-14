import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaTest

/-! # 任意带参数 Σ₁ 式的切片在两层间精确转移 -/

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
include hw oa lx pool sub real main choice sv

/-- 原来的真值集合随常值图移动，对目标集合中没有常值原像的点同样正确。 -/
theoremₛ Dj_real_d.pred_slice_l {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m)
    {a b U W} (ab : Rd_entry_d a b m) (uw : Rd_entry_d U W m)
    (all : ∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val a ∧ Formula.satisfies (ρ.push x) φ) :
    ∀ y : P.Domain, M.mem y.val W ↔ M.mem y.val b ∧ Formula.satisfies (η.push y) φ := by
  let σ := (ρ.push ⟨a,(main.1.bound_l ab).1⟩).push ⟨U,(main.1.bound_l uw).1⟩
  let τ := (η.push ⟨b,(main.1.bound_l ab).2⟩).push ⟨W,(main.1.bound_l uw).2⟩
  let f : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let g (i) := Term.bound (f i)
  have test {D : Structure.{u}} (r : Env D n) (x y z) :
      Formula.satisfies (((r.push x).push y).push z) (φ.bind g) ↔ Formula.satisfies (r.push z) φ :=
    (Formula.satisfies_rename _ f φ).trans (Formula.closed_env_l _ cp
      (funext (Fin.cases rfl (fun _ => rfl))))
  have guard : Pr_delta_d (pr_mem_m (.newest : Term (n+3)) (.bound 2)) := .member _ _
  have check : Pr_delta_d (pr_mem_m (.newest : Term (n+3)) (.bound 1)) := .member _ _
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l guard (pr_mem_closed_l _ _ rfl rfl) (hp.bind_l g)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) φ).mpr cp)
  intro y
  have e := real.pred_test_l Z hw oa lx src pool sub choice main sv dst check (pr_mem_closed_l _ _ rfl rfl)
    hψ cψ σ τ (Fin.cases uw (Fin.cases ab par)) (fun x =>
      (pr_mem_sat_l I k src (σ.push x) .newest (.bound 1)).trans ((all x).trans
        ((and_congr (pr_mem_sat_l I k src (σ.push x) .newest (.bound 2)) (test ρ ⟨a,(main.1.bound_l ab).1⟩ ⟨U,(main.1.bound_l uw).1⟩ x)).symm.trans (read _).symm))) y
  exact (pr_mem_sat_l I k dst (τ.push y) .newest (.bound 1)).symm.trans (e.trans
    ((read _).trans (and_congr (pr_mem_sat_l I k dst (τ.push y) .newest (.bound 2)) (test η ⟨b,(main.1.bound_l ab).2⟩ ⟨W,(main.1.bound_l uw).2⟩ y))))

end YesMetaZFC.SetTheory.InnerModel
