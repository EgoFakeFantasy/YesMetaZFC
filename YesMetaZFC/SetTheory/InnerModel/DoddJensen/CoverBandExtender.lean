import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandMatrix
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandDifference

/-! # 不要求 E ⊆ H 的长超幂库存 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P ρ b : M.Domain}
variable (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
  (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
  (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
  (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
  (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
  (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
  (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1


include hw fr lim lx ht xe xh ke oa lh src amen ah proj low old

theoremₛ Dj_band_pool_d.band_extender_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (kl : M.IsLimitOrdinal κ) (kd : M.mem κ δ) :
    Dj_ext_d k κ E δ δ F j H G ∧ Dj_projectable_d κ E H G ∧ Dj_distinguish_d G := by
  have test : Dj_table_trace_d k src κ E G :=
    pool.band_trace_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah proj low old
  have project := pool.band_project_l Z fr lim.1 lx xe
  have diff := pool.band_distinguish_l Z hw fr lim lx ht xe xh ke kl.2.1 oa lh src amen ah
  obtain_dep ⟨p,q,px,qx,fp,fq,onto⟩ :=
    ja_coordinates_l Z hw lim.1 lx kl (ja_value_ordinals_l K lim.1 lx κ ke)
  have pe := xe p px
  have qe := xe q qx
  have joint : Dj_directed_d κ δ j := fun _ _ => fr.combine_l Z pe qe fp fq onto
  have tr := ja_value_trans_l K lh
  refine ⟨⟨fr,fun _ h => h,⟨κ,kd⟩,joint,fun _ fg => ((pool _).mp fg).1,?_,?_⟩,project,diff⟩
  · intro f g fg gg
    let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
    exact pool.band_matrix_l Z (src := src) fr tr project test pe qe fp fq onto fg gg
      (φ := φ) (.atom ..) ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
      (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  · intro f g fg gg
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    exact pool.band_matrix_l Z (src := src) fr tr project test pe qe fp fq onto fg gg
      (φ := φ) (.mem ..) ⟨rfl,rfl⟩ (fun _ => Formula.satisfies_mem_iff ..)

end YesMetaZFC.SetTheory.InnerModel
