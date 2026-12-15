import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanMarker

/-! # 将失效标签送回一个实际可用标签 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Rj_algebra_d.span_clamp_l {G : M.Domain → Prop} {ok : M.Domain → Prop}
    (alg : Rj_algebra_d κ X G) (low : Rj_rel_d X G (fun x _ => ok x))
    (live : ∃ t, M.mem t X ∧ ok t) :
    ∃ z : M.Domain → M.Domain, Rj_expr_d X G z ∧
      (∀ x, M.mem x X → ok (z x)) ∧ ∀ x, M.mem x X → ok x → z x = x := by
  classical
  obtain ⟨t,tx,yes⟩ := live
  let z := fun x => if ok x then x else t
  refine ⟨z,⟨?_,?_⟩,?_,fun x _ a => ite_eq_left a⟩
  · intro x xx
    exact (Classical.em (ok x)).elim (fun h => by simpa only [z,ite_eq_left h] using xx)
      (fun h => by simpa only [z,ite_eq_right h] using tx)
  · have id := low.and_l alg (alg.id_l Z).graph
    have other := (low.neg_l alg).and_l alg (alg.const_l Z tx).graph
    apply (id.or_l alg other).congr_l
    intro x _ y _
    by_cases h : ok x <;> simp [z,h]
  · intro x _
    by_cases h : ok x
    · simpa only [z,ite_eq_left h] using h
    · simpa only [z,ite_eq_right h] using yes

end YesMetaZFC.SetTheory.InnerModel
