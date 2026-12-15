import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandExtender
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenValues

/-! # 混合代表逐个在 K 中及实际长幂良基限制 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P : M.Domain}

theoremₛ Dj_band_pool_d.band_core_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η)
    (lx : Ja_value_d A η X) (xh : M.MemberSubset X H) (ke : M.mem κ η)
    (oa : M.IsOrdinal α) (lh : Ja_value_d A α H) (src : Spred_d I c H P R)
    (amen : Ra_closed_d P H) (ch : Dj_core_d k ω H) (cp : Dj_core_d k ω P)
    (ce : Dj_core_d k ω E) (pool : Dj_band_pool_d k ω κ η c H E G)
    (fg : M.mem f G) : Dj_core_d k ω f := by
  obtain_dep ⟨_,s,se,e,ee,u,fe,fu,rep,cf⟩ := (pool f).mp fg
  obtain_dep ⟨U,sp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := s) (c := c) (X := H)
  have sh := xh s (ja_value_ordinals_l K lim.1 lx s se)
  have kh := xh κ (ja_value_ordinals_l K lim.1 lx κ ke)
  have cu := sp.amen_core_l Z hw oa lh src amen ch cp sh ((sp u).mpr ⟨fu,rep⟩)
  obtain_dep ⟨v,cv,comp⟩ := (ch.transitive_l Z kh).comp_l Z hw (ch.transitive_l Z sh)
    ch (ce.transitive_l Z ee) cu fe fu
  exact cp0_unique_l Z.1 fe fu comp cf ▸ cv

variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

omit Z in
theoremₛ Dj_long_wf_d.band_raw_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η)
    (lx : Ja_value_d A η X) (xh : M.MemberSubset X H) (ke : M.mem κ η)
    (oa : M.IsOrdinal α) (lh : Ja_value_d A α H) (src : Spred_d J c H P R)
    (amen : Ra_closed_d P H) (ch : Dj_core_d l ω H) (cp : Dj_core_d l ω P)
    (ce : Dj_core_d l ω E) (pool : Dj_band_pool_d l ω κ η c H E G)
    (wf : Dj_long_wf_d l ω κ j δ) :
    ∃ T F, Dj_ext_raw_d l κ δ j G T F := by
  exact wf.program_raw_l C hw ch (ja_value_trans_l (ZF.models_kpi_l z) lh)
    (xh κ (ja_value_ordinals_l (ZF.models_kpi_l z) lim.1 lx κ ke)) (fun f fg =>
      ⟨((pool _).mp fg).1,pool.band_core_l z hw lim lx xh ke oa lh src amen ch cp ce fg⟩)

end YesMetaZFC.SetTheory.InnerModel
