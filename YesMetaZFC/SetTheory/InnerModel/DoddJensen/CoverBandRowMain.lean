import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowRange

/-! # 低库存的真主图是高库存主图的限制 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable {G C m m' : M.Domain}

theoremₛ Dj_principal_d.band_row_agree_l (main : Dj_principal_d κ δ C U T L m)
    (low : Dj_principal_d κ δ H G V W m') (inc : M.MemberSubset H C)
    (sub : M.MemberSubset G U)
    (bridge : ∀ g, M.mem g G → ∀ ξ, M.mem ξ δ → ∀ x,
      Dj_realize_d W g ξ x ↔ Dj_realize_d L g ξ x) :
    ∀ x y, Rd_entry_d x y m' ↔ M.mem x H ∧ Rd_entry_d x y m := by
  have send x y (xy : Rd_entry_d x y m') : M.mem x H ∧ Rd_entry_d x y m := by
    obtain_dep ⟨xh,g,gg,cg,ξ,xd,vy⟩ := (low.2 x y).mp xy
    exact ⟨xh,(main.2 x y).mpr
      ⟨inc _ xh,g,sub _ gg,cg,ξ,xd,(bridge g gg ξ xd y).mp vy⟩⟩
  intro x y
  refine ⟨send x y,?_⟩
  rintro ⟨xh,xy⟩
  obtain_dep ⟨z,_,xz⟩ := low.1.2.1 x xh
  exact (fn0_function_l k main.1).1.2 x z y (send x z xz).2 xy ▸ xz

end YesMetaZFC.SetTheory.InnerModel
