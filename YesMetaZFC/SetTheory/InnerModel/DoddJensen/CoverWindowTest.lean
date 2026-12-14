import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowColumns
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTarski

/-! # 可在模型内量化的逆像恢复条件

用内部 Σ₁ 码的见证而不是外部公式族定义候选子结构。
坍塌图、逆像谓词与相对可构造性均由内部对象作证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (k : M.Models KP) in
set_predicate Dj_window_test_d / dj_window_test_m (ω d Y W) in M using (kp_pair_l k) :=
  ⟪W ⊆ Y ∧ ∀ u ∈ W, ∀ a n F r, Ss1_formula_d(ω,a,n,F,r) → ∀ i ∈ ω, ∀ b ∈ ω, ∀ s,
    Formula.satisfies_isFunctionFromTo_iff(s,b,W) →
    (∃ z ∈ Y, Ssk_wit_d(ω,d,Y,u,a,i,s,z)) → ∃ z ∈ W, Ssk_wit_d(ω,d,Y,u,a,i,s,z)⟫

variable (k : M.Models KP) in
set_predicate Dj_window_seal_d / dj_window_seal_m (ω A Y V d p) in M using k, k.1 :=
  ⟪p ∈ Y ∧ ∀ W, p ∈ W → A ∈ W → Dj_window_test_d(ω,d,Y,W) →
    ∀ X F B U, Formula.satisfies_isTransitive_iff(X) → Fn0_d(W,X,F) →
    (∀ x ∈ X, ∃ a, rd_entry0_sat_l(a,x,F)) →
    (∀ a b x y, rd_entry0_sat_l(a,x,F) → rd_entry0_sat_l(b,y,F) → (a ∈ b ↔ x ∈ y)) →
    rd_entry0_sat_l(A,B,F) → (∀ x, x ∈ U ↔ ∃ y ∈ V, rd_entry0_sat_l(y,x,F)) →
    Ja_member_d(B,U)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Dj_window_test_d.elementary_l (hw : M.IsOmega ω)
    (sy : Spred_d I d Y V S) (ty : M.TransitiveSet Y)
    (test : Dj_window_test_d k ω d Y W)
    (sub : Ssub_d I d c Y S W R) : Spred_s1sub_d I sub := by
  obtain_dep ⟨u,uw⟩ := sub.target.2.1
  apply spred_s1sub_of_witness_l k sy sub
  intro n φ hp cp ρ inside ex
  obtain_dep ⟨a,m,F,r,i,b,s,ha,iw,bw,fs,law⟩ :=
    pr_s1_query_l Z hw sy ty test.1 uw hp cp ρ inside
  obtain ⟨y,good⟩ := ex
  obtain_dep ⟨z,zw,pass⟩ := test.2 u uw a m F r ha i iw b bw s fs
    ⟨y.val,y.property,(law y).mpr good⟩
  exact ⟨⟨z,test.1 _ zw⟩,zw,(law _).mp pass⟩

end YesMetaZFC.SetTheory.InnerModel
