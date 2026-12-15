import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowRaw

/-! # 低行的每一个成员仍由低行的同一坐标实现 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G C : M.Domain}
variable (real : Dj_real_d k κ E δ δ F j C U T L)
  (tr : M.TransitiveSet H)
  (sub : M.MemberSubset G U)
  (low : ∀ g, M.mem g G → Fn0_d κ H g)
  (crop : ∀ f, M.mem f U →
    ∃ g, M.mem g G ∧ ∀ i y, Rd_entry_d i y f → M.mem y H → Rd_entry_d i y g)

include real tr sub low crop


theoremₛ Dj_real_d.band_row_below_l {x y h ξ}
    (hg : M.mem h G) (xd : M.mem ξ δ) (vx : Dj_realize_d L h ξ x)
    (yx : M.mem y x) :
    ∃ g ζ, M.mem g G ∧ M.mem ζ δ ∧ Dj_realize_d L g ζ y := by
  let b : Dj_term_m U δ := ⟨h,ξ,sub _ hg,xd⟩
  have bx : b.value L x := vx
  obtain ⟨a,ay⟩ := real.onto_l Z ((real.trans_l Z) _ (real.bound_l Z bx) _ yx)
  obtain_dep ⟨g,gg,cut⟩ := crop _ a.member
  let d : Dj_term_m U δ := ⟨g,a.pt,sub _ gg,a.index⟩
  have test := (real.member_l Z ay bx).mp yx
  obtain_dep ⟨ζ,p,q,sd,ap,bq⟩ := real.joint a.index b.index
  have same : a.test d κ j Eq := by
    apply (real.test_l Z sd ap ap (real.equal _ _ a.member d.member)).mpr
    refine (real.pull_two_l Z sd ap bq test).mono_l ?_
    rintro t ⟨i,l,ti,_,u,v,iu,lv,uv⟩ i' i'' ti' ti''
    have vh := ((low _ hg).bound_l lv).2
    have ig := cut i u iu (tr v vh _ uv)
    have first := (fn0_function_l k ap.1).1.2 t i i' ti ti'
    have next := (fn0_function_l k ap.1).1.2 t i i'' ti ti''
    exact ⟨u,u,first ▸ iu,next ▸ ig,rfl⟩
  obtain_dep ⟨z,_,dz⟩ := real.value_l Z d
  have yz := (real.eq_l Z ay dz).mpr same
  exact ⟨g,a.pt,gg,a.index,yz.symm ▸ dz⟩

end YesMetaZFC.SetTheory.InnerModel
