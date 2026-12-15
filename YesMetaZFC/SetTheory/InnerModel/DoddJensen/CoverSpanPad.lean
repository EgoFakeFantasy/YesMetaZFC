import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanHalt
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStep

/-! # 同一内部程序的漏集上移，不把较高支撑误作首投影 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ σ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_pr1_d.span_pad_l (cl : Rd_closed_d H)
    (proj : Ra_pr1_d k ω c H θ) (th : M.mem θ H) (low : M.MemberSubset θ σ) :
    ∃ D, Ra_s1_subset_d I ω c H σ D ∧ ¬ M.mem D H := by
  obtain_dep ⟨A,miss,a,n,F,r,b,s,u,i,ha,hb,hs,hu,hi,read⟩ := proj.2.1
  obtainₛ D, test := ⟪x ∈ σ | Ssk_wit_d(ω,c,H,u,a,i,s,x)⟫ using I
  refine ⟨D,⟨a,n,F,r,b,s,u,i,ha,hb,hs,hu,hi,test⟩,fun dh => miss ?_⟩
  obtain_dep ⟨V,vh,first⟩ := cl.exists_l k .diff th dh th
  obtain_dep ⟨U,uh,last⟩ := cl.exists_l k .diff th vh th
  have eq : U = A := by
    refine Z.1.eq_of_same_members U A fun x => (last x).trans (Iff.trans ?_ (read x).symm)
    refine and_congr_right fun hx => ?_
    constructor
    · intro no
      exact ((test x).mp (Classical.byContradiction fun out => no ((first x).mpr ⟨hx,out⟩))).2
    · intro yes out
      exact ((first x).mp out).2 ((test x).mpr ⟨low x hx,yes⟩)
  exact eq ▸ uh

end YesMetaZFC.SetTheory.InnerModel
