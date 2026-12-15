import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanBoard

/-! # 只由层高和有序对关系给每个低域取号 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ja_value_d.span_index_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X) (ht : Ra_height_d η X)
    (pred : M.IsSetRelationOn I R η) (u : M.Domain) (ux : M.mem u X) :
    ∃ i f, M.mem i η ∧ M.mem f X ∧ M.IsSetInjectionFromTo I f u i := by
  have p : ∀ x, M.mem x R → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l := by
    intro x xr
    obtain_dep ⟨i,l,il⟩ := pred.1 x xr
    have h := pred.2 i l ⟨x,il,xr⟩
    exact ⟨i,l,le.1.mem h.1,le.1.mem h.2,il⟩
  obtain_dep ⟨z,ze⟩ := le.2.1
  obtain_dep ⟨D,i,f,_,tr,ud,ie,fx,inj⟩ := lx.band_finite_ball_l Z hw le ht ze p ux
  obtain_dep ⟨g,gx,gi⟩ := ja_restrict_injection_l Z le.1 lx fx ux
    (ja_value_ordinals_l K le.1 lx i ie) inj (tr u ud)
  exact ⟨i,g,ie,gx,gi⟩

end YesMetaZFC.SetTheory.InnerModel
