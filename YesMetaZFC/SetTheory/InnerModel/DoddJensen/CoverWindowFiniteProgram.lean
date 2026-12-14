import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections

/-! # 从同一三槽式给出的内部有限低名恢复原生生成关系 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_finite_program_l
    (hw : M.IsOmega ω) (src : Spred_d I c H R S)
    (tr : M.TransitiveSet H) (lim : M.IsLimitOrdinal θ) (low : M.MemberSubset θ H)
    (ph : M.mem p H) {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (names : ∀ x, M.mem x H → ∃ t, M.mem t H ∧ Finite_d I ω t ∧ M.MemberSubset t θ ∧
      ∀ ξ : Env (smdl_structure_l I (R := S) src.1.2.1) 3,
        (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x)) :
    Ra_r1_gen_d k ω c H θ p := by
  intro x xh
  obtain_dep ⟨t,th,fin,part,spec⟩ := names x xh
  have un : M.IsUnionOf θ θ := fun x =>
    ⟨lim.2.2 x,fun ⟨b,br,xb⟩ => lim.1.transitive b br x xb⟩
  obtain_dep ⟨u,ur,bound⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 fin part
  obtain_dep ⟨m,mw,le⟩ := fin
  obtain_dep ⟨n,s,nw,_,fn⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  obtain_dep ⟨a,l,F,r,i,e,ha,iw,ew,en,read⟩ := pr_s1_finite_value_l I Z hw nw hp cp
  obtain_dep ⟨V,fv,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw)
    en (fn.1.1.mono_target_l I part) ur
  refine ⟨a,l,F,r,i,e,V,ha,iw,ew,fv,?_⟩
  intro y yh
  exact (read fn.1.1 fn.2 bound (fv.mono_target_l I low) app src tr ph th ⟨y,yh⟩).trans
    (spec _ rfl rfl)


end YesMetaZFC.SetTheory.InnerModel
