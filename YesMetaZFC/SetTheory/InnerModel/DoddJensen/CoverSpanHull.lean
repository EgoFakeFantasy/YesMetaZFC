import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSeed

/-! # 一张唯一低名查询已足以使实际双谓词壳包含整座上层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ dj_span_hull_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (amen : Ra_closed_d P H)
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ph : M.mem p H) (bh : M.MemberSubset B H)
    (names : ∀ x, M.mem x H → ∃ t, M.mem t B ∧
      ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x)) :
    ∃ T r L G, (∀ x, M.mem x T ↔ M.mem x B ∨ x = p) ∧
      M.IsOrdinal r ∧ Ra_order_value_d R r H L ∧ Ra_sw_hull_d k ω P H L T G ∧
      M.MemberSubset H G := by
  obtainₛ T, seed := ⟪B ∪ {p}⟫
  have th : M.MemberSubset T H := fun x xt =>
    ((seed x).mp xt).elim (bh x) (fun e => e.symm ▸ ph)
  obtain_dep ⟨r,J,orr,ord⟩ := ja_order_rep_l Z oa lh
  obtain_dep ⟨G,hull⟩ := dj_window_kernel_l Z ω P J th
  refine ⟨T,r,J,G,seed,orr,ord,hull,?_⟩
  intro x xh
  obtain_dep ⟨t,tb,test⟩ := names x xh
  have pg := hull.1 p ((seed p).mpr (.inr rfl))
  have tg := hull.1 t ((seed t).mpr (.inl tb))
  let ρ : Env N 2 := ⟨Fin.cases ⟨t,bh _ tb⟩ (fun _ => ⟨p,ph⟩),fun _ => ⟨p,ph⟩⟩
  have inside : ∀ i, M.mem (ρ.bound i).val G := Fin.cases tg (fun _ => pg)
  obtain ⟨u,ug,hit⟩ := hull.2.1.window_witness_l Z hw oa lh orr ord src amen pg hp cp ρ
    inside ⟨⟨x,xh⟩,(test (ρ.push ⟨x,xh⟩) rfl rfl).mpr rfl⟩
  have eq : u.val = x := (test (ρ.push u) rfl rfl).mp hit
  exact eq ▸ ug

end YesMetaZFC.SetTheory.InnerModel
