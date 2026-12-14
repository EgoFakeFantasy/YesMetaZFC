import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandActive

/-! # 用有解域上的回缩作内层选择

不将“外索引处都有见证”误当成“整个内支撑上都有见证”。
先把内支撑缩到真正有解的坐标，保持外索引上的全部取值。 -/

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

include hw oa lh src amen ah proj

theoremₛ Dj_sigma_pool_d.band_partial_l (sp : Dj_sigma_pool_d k ω s c H U)
    (sr : M.mem s ρ) (sh : M.MemberSubset s H) (sm : M.mem s H)
    {n : Nat} (r : Fin n → M.Domain) (ru : ∀ i, M.mem (r i) U)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ne : ∃ x, M.mem x s ∧ ∃ ξ : Env N n, (∀ i, Rd_entry_d x (ξ.bound i).val (r i)) ∧
      ∃ y, Formula.satisfies (ξ.push y) φ) :
    ∃ g, M.mem g U ∧ ∀ x, M.mem x s →
      (∃ ξ : Env N n, (∀ i, Rd_entry_d x (ξ.bound i).val (r i)) ∧
        ∃ y, Formula.satisfies (ξ.push y) φ) →
      ∃ ζ : Env N (n+1), (∀ i, Rd_entry_d x (ζ.bound i).val (Fin.cases g r i)) ∧
        Formula.satisfies ζ φ := by
  obtain_dep ⟨D,dh,ds,read⟩ := sp.band_active_l Z hw oa lh src amen proj sr sh r ru hp cp
  obtain_dep ⟨x,xs,hit⟩ := ne
  obtain_dep ⟨b,bh,fb,ib⟩ := lh.band_ident_l Z oa sm
  obtain_dep ⟨q,qh,fq,fix⟩ := dj_band_clamp_l Z oa lh sm dh ⟨x,(read x xs).mpr hit⟩ bh fb
  have fs := fq.mono_target_l ds
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice fun i =>
    sp.band_change_l Z hw oa lh src amen ah sp sh sh qh fs (ru i)
  have pick : Dj_table_uniform_d k src s U := sp.table_pick_l Z hw oa lh (low := src) amen ah sh
  obtain_dep ⟨g,gu,sel⟩ := pick u (fun i => (hu i).1) hp cp (by
    intro v vs
    obtain_dep ⟨w,wd,vw⟩ := fq.2.1 v vs
    obtain ⟨ξ,values,truth⟩ := (read w (ds w wd)).mp wd
    exact ⟨ξ,fun i => ((hu i).2.value_l fs ((sp _).mp (ru i)).1 vw).mpr (values i),truth⟩)
  refine ⟨g,gu,fun v vs ok => ?_⟩
  obtain ⟨ζ,val,sat⟩ := sel v vs
  have vv := fix v v (ib v vs) ((read v vs).mpr ok)
  exact ⟨ζ,Fin.cases (val 0) (fun i =>
    ((hu i).2.value_l fs ((sp _).mp (ru i)).1 vv).mp (val i.succ)),sat⟩

end YesMetaZFC.SetTheory.InnerModel
