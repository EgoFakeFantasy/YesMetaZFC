import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanShort
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLowName

/-! # 真低投影给一个严格较早层内的统一有限名 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H R V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ Ra_pr1_d.span_short_names_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η)
    (lx : Ja_value_d R η X) (oa : M.IsOrdinal a) (lh : Ja_value_d R a H)
    (sub : M.MemberSubset X H) (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (proj : Ra_pr1_d k ω c H θ) (te : M.mem θ η) :
    ∃ p B, M.mem p H ∧ M.mem B X ∧ ∀ x, M.mem x H → ∃ t, M.mem t B ∧
      ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = x) := by
  have tr := ja_value_trans_l K lh
  have cx := (ja_value_closed_l K le.1 lx).1
  have zx := ja_value_ordinals_l K le.1 lx _ ze
  have tx := ja_value_ordinals_l K le.1 lx _ te
  obtain_dep ⟨w,wx,pair⟩ := cx.exists_l k .pair tx zx tx
  obtain_dep ⟨b,be,B,lb,wb⟩ := (ja_limit_l K le lx w).mp wx
  have ob := le.1.mem be
  have bx := ja_value_mem_l K be lb lx
  have tb := ja_value_trans_l K lb
  obtain_dep ⟨s,sx,read⟩ := ja_ordinal_part_l Z le.1 lx bx
  have os : M.IsOrdinal s := KP.ordinal_of_transitive_l k
    (fun x xs y yx => (read y).mpr ⟨tb x ((read x).mp xs).1 y yx,((read x).mp xs).2.mem yx⟩)
    (fun x xs => ((read x).mp xs).2)
  have ts := (read θ).mpr ⟨tb w wb θ ((pair θ).mpr (.inl rfl)),le.1.mem te⟩
  have zs := (read ζ).mpr ⟨tb w wb ζ ((pair ζ).mpr (.inr rfl)),le.1.mem ze⟩
  have ls : M.IsLimitOrdinal s := by
    refine ⟨os,⟨ζ,zs⟩,fun x xs => ?_⟩
    obtain_dep ⟨y,oy,xy⟩ := KP.ordinal_successor_l k (os.mem xs)
    exact ⟨y,(read y).mpr ⟨rd_succ_closed_l k (ja_value_closed_l K ob lb).1
      ((read x).mp xs).1 xy,oy⟩,xy.predecessor_mem⟩
  have bound x (xr : M.mem x R) : ∃ i, M.mem i ζ ∧ ∃ l, M.mem l ζ ∧ KPair_d M x i l := by
    obtain_dep ⟨i,l,il⟩ := pred.1 x xr
    have h := pred.2 i l ⟨x,il,xr⟩
    exact ⟨i,h.1,l,h.2,il⟩
  obtain_dep ⟨D,dx,sq⟩ := ja_prod_l k cx zx zx
  have rh := sub _ ((ja_value_closed_l K le.1 lx).2 D dx R (show Ra_cut_d R D R from
    ⟨fun x xr => ⟨(sq x).mpr (bound x xr),xr⟩,fun _ _ h => h⟩))
  obtain_dep ⟨W,miss,query⟩ := proj.2.1
  obtain_dep ⟨p,gen⟩ := dj_sigma_generated_l Z hw oa lh bound src os (tr _ (sub _ sx))
    (ra_limit_omega_l Z hw ls) (os.transitive _ zs) ts miss query
  have ph : M.mem p H := by
    obtain_dep ⟨_,_,_,_,_,_,_,seed,hull⟩ := gen
    exact hull.1 _ ((seed p).mpr (.inr rfl))
  obtain_dep ⟨q,qh,_,names⟩ := gen.window_low_name_l Z hw oa lh ob lb read ls (tr _ (sub _ bx))
    (fun _ h => .inl h) rh ph src (sub _ sx)
  refine ⟨q,B,qh,bx,fun x xh => ?_⟩
  obtain_dep ⟨t,tx,_,_,test⟩ := names x xh
  exact ⟨t,tx,test⟩

end YesMetaZFC.SetTheory.InnerModel
