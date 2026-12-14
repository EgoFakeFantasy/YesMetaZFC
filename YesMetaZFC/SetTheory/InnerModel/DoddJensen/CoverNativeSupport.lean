import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTableAccess
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild

/-! # 用共同的内有限序数名判定低层对象

在不同高度分别检查同一枚有限序数名。证书在各自高度内取得，
不要求外部枚举，也不要求两份证书相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R P S D G : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C P S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1


noncomputable def dj_native_read_m : Formula 1 3 :=
  .existsE (.existsE (pr_base_m (ra_si_name_m (.bound 4) (.bound 1) (.bound 0)
    (.bound 3) (.bound 2))))

theoremₛ dj_native_read_sigma_l : Pr_sigma1_d dj_native_read_m :=
  .existsE (.existsE (.bounded (.pure (ra_si_name_delta_l ..))))

theoremₛ dj_native_read_closed_l : dj_native_read_m.FreeClosed :=
  pr_base_closed_l _ (ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)

theoremₛ dj_native_read_sat_l (tr : M.TransitiveSet C) (ξ : Env N 3) :
    Formula.satisfies ξ dj_native_read_m ↔ ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧
      Ra_si_name_d (ξ.bound 2).val T W (ξ.bound 1).val (ξ.bound 0).val := by
  have test (t w : N.Domain) : Formula.satisfies ((ξ.push t).push w)
      (pr_base_m (ra_si_name_m (.bound 4) (.bound 1) (.bound 0) (.bound 3) (.bound 2))) ↔
        Ra_si_name_d (ξ.bound 2).val t.val w.val (ξ.bound 1).val (ξ.bound 0).val :=
    (pr_base_sat_l I k hs tr _ _ (ra_si_name_delta_l ..)).trans (ra_si_name_sat_l k ..)
  simp only [dj_native_read_m,Formula.satisfies_exists_iff,test]
  exact ⟨fun ⟨t,w,r⟩ => ⟨_,t.property,_,w.property,r⟩,
    fun ⟨t,tc,w,wc,r⟩ => ⟨⟨t,tc⟩,⟨w,wc⟩,r⟩⟩

include hC in
theoremₛ dj_native_read_query_l (ac : M.mem A C) :
    Dj_query_d N (n := 2) (fun x => ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧
      Ra_si_name_d A T W (x 0).val (x 1).val) := by
  let f : Fin 3 → Fin 2 ⊕ N.Domain :=
    Fin.cases (.inl 1) (Fin.cases (.inl 0) (fun _ => .inr ⟨A,ac⟩))
  exact ⟨3,dj_native_read_m,f,dj_native_read_sigma_l,dj_native_read_closed_l,fun x =>
    dj_native_read_sat_l Z hs (ja_value_trans_l K hC) _⟩

end YesMetaZFC.SetTheory.InnerModel
