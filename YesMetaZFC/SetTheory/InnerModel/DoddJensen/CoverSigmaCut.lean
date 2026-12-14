import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaIndex

/-! # 逐个低集合传递同一个 Σ₁ 谓词

低层图 j 与长幂常值图 m 仅要求在 L 上同像。ρ 可含 X 中不在 L 的元素；
η 的值通过 m 取得。两个集合都在实际低层中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L β Y δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ke : M.mem κ β) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal β) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R β L α X Y)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (no : ∀ s, M.mem s β → ∀ p, ¬ Ra_generated_d k ω R X s p)
  (ll : Ja_value_d R β L)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include hw ke wk le rel gap src pool no ll real main choice sv dst

theoremₛ Dj_real_d.indexed_slice_l
    (same : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y m)
    {t t' f} (move : Rd_entry_d t t' j) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f t κ)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m) :
    ∃ D D', M.mem D L ∧ M.mem D' A ∧ Rd_entry_d D D' j ∧
      M.MemberSubset D t ∧ M.MemberSubset D' t' ∧
      (∀ x : N.Domain, M.mem x.val D ↔ M.mem x.val t ∧ Formula.satisfies (ρ.push x) φ) ∧
      ∀ y : P.Domain, M.mem y.val D' ↔ M.mem y.val t' ∧ Formula.satisfies (η.push y) φ := by
  have tl := real.inject.1.input_mem_of_pairMember move
  obtain_dep ⟨D,dl,dt,read⟩ := gap.indexed_slice_l Z hw ke wk le rel src no ll tl fl inj hp cp ρ
  obtain_dep ⟨D',da,dd⟩ := real.inject.1.2.2 _ dl
  have sub : M.MemberSubset κ X := (ja_value_trans_l K gap.level) _
    (ja_value_ordinals_l K gap.ordinal gap.level _ (gap.above _ ke))
  have out := real.pred_slice_l Z hw gap.ordinal gap.level src pool sub choice main sv dst hp cp
    ρ η par (same _ _ move) (same _ _ dd) read
  refine ⟨D,D',dl,da,dd,dt,fun y hy => ?_,read,out⟩
  exact ((out ⟨y,real.trans_l Z _ (main.1.bound_l (same _ _ dd)).2 _ hy⟩).mp hy).1

end YesMetaZFC.SetTheory.InnerModel
