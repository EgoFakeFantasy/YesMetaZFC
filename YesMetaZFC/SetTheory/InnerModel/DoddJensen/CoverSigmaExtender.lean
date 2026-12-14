import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaChoice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaAction

/-! # 首遗漏前驱上带 Σ₁ 代表的长超幂

沿与原层相同的 j、κ、δ，重新证明换坐标和 Łoś 的所有库存义务。
新代表可以在 X 外，故此处不声称常值图共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ j R α X c E η L Y B : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 新库存的良基实现、选择及其常值有界图。 -/
theoremₛ Ra_first_gap_d.sigma_extender_l (hw : M.IsOmega ω)
    (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
    (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
    (gap : Ra_first_gap_d R η L α X Y)
    (src : Spred_d I c X R E) (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
    (ll : Ja_value_d R η L) (lim : M.IsLimitOrdinal κ)
    (s : Dj_frame_d k κ L δ B j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cx : Dj_core_d k ω X) (cr : Dj_core_d k ω R) :
    ∃ G T F m, Dj_sigma_pool_d k ω κ c X G ∧ Dj_real_d k κ L δ δ B j X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m := by
  have inc := ja_value_mono_l K gap.above ll gap.level
  have kx := inc κ (ja_value_ordinals_l K le.1 ll κ ke)
  have tr := ja_value_trans_l K gap.level
  have sub : M.MemberSubset κ X := tr _ kx
  obtain_dep ⟨G,pool⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := X)
  obtain_dep ⟨T,F,col⟩ := wf.sigma_raw_l C hw gap.ordinal gap.level src cx cr kx pool
  have real : Dj_real_d k κ L δ δ B j X G T F :=
    ⟨pool.extender_l Z hw ke wk le rel gap src no ll lim s kd,
      pool.reindex_l Z hw gap.ordinal gap.level src sub inc,
      pool.distinguish_l Z hw gap.ordinal gap.level src sub,col⟩
  have choice := pool.choice_l Z hw src ke wk le rel gap no ll
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xh =>
    pool.constant_l Z hw gap.ordinal gap.level src sub xh)
  exact ⟨G,T,F,m,pool,real,choice,main,tr,real.trans_l Z,main.1,real.principal_delta_l Z main choice⟩

end YesMetaZFC.SetTheory.InnerModel
