import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFiber

/-! # 第一主码上的任意低 Σ₁ 遗漏，不假定主码属于该层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_r1_d.window_fiber_l {e N}
    (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H)
    (sh : Spred_d I e H A N) (pr : Ra_pr1_d k ω e H θ)
    (ph : M.mem p H) (h : Ra_r1_d k ω A δ e H θ p α Y V d S)
    (amen : Ra_closed_d V Y) (ay : M.mem A Y) (ey : M.mem η Y)
    (lim : M.IsLimitOrdinal η) (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η)
    (ze : M.mem ζ η) (inc : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω d Y β D) (miss : ¬ M.mem D E)
    :
    (∃ σ q T r L H', M.mem σ η ∧ M.mem ζ σ ∧ M.mem β σ ∧ M.mem q Y ∧
      (∀ x, M.mem x T ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal r ∧ Ra_order_value_d A r Y L ∧
      Ra_sw_hull_d k ω V Y L T H' ∧ M.MemberSubset η H') ∨
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q D ∧
        Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  apply dj_window_fiber_l Z hw h.index.1 h.level h.model amen ay ey lim le rel ze inc
    num be query miss
  intro b X B U c R j ν ob lx _ ht ln sx f ba col
  exact h.window_inverse_l Z hw od lh sh pr ph ob lx ht ln sx (f.s0_l I) ba col

end YesMetaZFC.SetTheory.InnerModel
