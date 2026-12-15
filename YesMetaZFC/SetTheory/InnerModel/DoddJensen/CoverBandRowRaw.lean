import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowCrop

/-! # 从高层的实际坍塌取回低层内部良基性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k



variable {G : M.Domain}

theoremₛ Dj_band_drop_d.band_widen_l (sub : M.MemberSubset G U)
    (bad : Dj_band_drop_d ω κ j δ G) : Dj_band_drop_d ω κ j δ U := by
  obtain_dep ⟨a,b,fa,fb,step⟩ := bad
  exact ⟨a,b,fa.retarget_l (fun _ _ iy => sub _ (fa.bound_l iy).2),fb,step⟩

variable (C : M.Models ZFC) in
theoremₛ Dj_ext_raw_d.band_narrow_l (hw : M.IsOmega ω)
    (sub : M.MemberSubset G U)
    (raw : Dj_ext_raw_d (ZF.modelsKP (ZFC.models_zf_l C)) κ δ j U T L) :
    ∃ T' L', Dj_ext_raw_d (ZF.modelsKP (ZFC.models_zf_l C)) κ δ j G T' L' := by
  apply (dj_band_raw_iff_l C hw).mpr
  exact fun bad => raw.band_no_drop_l C hw (bad.band_widen_l sub)

end YesMetaZFC.SetTheory.InnerModel
