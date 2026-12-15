import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandProject

/-! # 在内层共同支撑上区分代表 -/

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


include hw fr lim lx ht xe xh ke kn oa lh src amen ah

theoremₛ Dj_band_pool_d.band_distinguish_l (pool : Dj_band_pool_d k ω κ η c H E G) :
    Dj_distinguish_d G := by
  intro f g fg gg
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  have hg : ∀ l, M.mem (h l) G := Fin.cases fg (fun _ => gg)
  obtain_dep ⟨s,e,U,se,ee,fe,sp,r,ru,cr⟩ :=
    pool.band_common_l Z hw fr lim lx ht xe xh ke kn oa lh src amen ah h hg
  have sm := xh s (ja_value_ordinals_l K lim.1 lx s se)
  have sh := ja_value_trans_l K lh s sm
  obtain_dep ⟨u,uu,diff⟩ :=
    sp.amen_distinguish_l Z hw oa lh src amen ah sh (r 0) (r 1) (ru 0) (ru 1)
  obtain_dep ⟨v,vg,cv⟩ := pool.band_column_l Z se ee fe sp uu
  refine ⟨v,vg,fun i x y z ix iy iz => ?_⟩
  obtain_dep ⟨l,_,il⟩ := fe.2.1 i (cv.1.bound_l iz).1
  exact diff l x y z (((cr 0).value_l fe ((sp _).mp (ru 0)).1 il).mp ix)
    (((cr 1).value_l fe ((sp _).mp (ru 1)).1 il).mp iy)
    ((cv.value_l fe ((sp _).mp uu).1 il).mp iz)

end YesMetaZFC.SetTheory.InnerModel
