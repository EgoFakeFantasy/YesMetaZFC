import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanTrap

/-! # An external ternary Sigma-one readout gives one actual core graph on the target -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include Z


theoremₛ dj_span_image_l (hw : M.IsOmega ω) (tr : M.TransitiveSet L)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ν : Env N₂ 1) :
    ∃ B, Dj_core_d k ω B ∧ ∀ x y : N₂.Domain, Rd_entry_d x.val y.val B ↔
      Formula.satisfies ((ν.push x).push y) φ := by
  obtain_dep ⟨J,sq⟩ := KP.kprod_exists_l k L L
  obtain ⟨ψ,ds,cc,turn⟩ := dj_sigma_pairs_l Z (n := 1) hp cp
  obtain_dep ⟨Q₀,cq₀,qj,cut⟩ := cq.amen_cut_l Z hw ct tr dst (ct.product_l Z hw ct sq) ds cc ν
  obtain ⟨_,test⟩ := turn dst tr cl ν sq qj cut
  exact ⟨Q₀,cq₀,fun x y => test x y x.property y.property⟩

end YesMetaZFC.SetTheory.InnerModel
