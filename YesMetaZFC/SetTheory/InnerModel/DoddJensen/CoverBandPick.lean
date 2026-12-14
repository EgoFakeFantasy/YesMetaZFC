import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandPartial

/-! # 混合表库的统一见证

选择函数同样属于原混合表库，且使用与全部参数完全相同的外索引。 -/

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

include hw fr lim lx ht xe xh ke kn oa lh src amen ah proj low

theoremₛ Dj_band_pool_d.band_pick_l (pool : Dj_band_pool_d k ω κ η c H E G) :
    Dj_table_uniform_d k src κ G := by
  intro n h hg φ hp cp all
  obtain_dep ⟨s,e,U,se,ee,fe,sp,r,ru,cr⟩ :=
    pool.band_common_l Z hw fr lim lx ht xe xh ke kn oa lh src amen ah h hg
  have sm := xh s (ja_value_ordinals_l K lim.1 lx s se)
  have sh := (ja_value_trans_l K lh) s sm
  have active i x (ix : Rd_entry_d i x e) :
      ∃ ξ : Env N n, (∀ l, Rd_entry_d x (ξ.bound l).val (r l)) ∧
        ∃ y, Formula.satisfies (ξ.push y) φ := by
    obtain ⟨ξ,v,hit⟩ := all i (fe.bound_l ix).1
    exact ⟨ξ,fun l => ((cr l).value_l fe ((sp _).mp (ru l)).1 ix).mp (v l),hit⟩
  obtain_dep ⟨a,ak⟩ := kn
  obtain_dep ⟨b,bs,ab⟩ := fe.2.1 a ak
  obtain_dep ⟨g,gu,sel⟩ := sp.band_partial_l Z hw oa lh src amen ah proj
    (low s se) sh sm r ru hp cp ⟨b,bs,active a b ab⟩
  obtain_dep ⟨v,vg,cv⟩ := pool.band_column_l Z se ee fe sp gu
  refine ⟨v,vg,fun i ik => ?_⟩
  obtain_dep ⟨x,xs,ix⟩ := fe.2.1 i ik
  obtain ⟨ζ,val,sat⟩ := sel x xs (active i x ix)
  exact ⟨ζ,Fin.cases ((cv.value_l fe ((sp g).mp gu).1 ix).mpr (val 0)) (fun l =>
    ((cr l).value_l fe ((sp _).mp (ru l)).1 ix).mpr (val l.succ)),sat⟩

end YesMetaZFC.SetTheory.InnerModel
