import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandHull

/-! # 任意序数对谓词下低元素的可小编号传递容器 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ja_value_d.band_finite_ball_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
    (ze : M.mem ζ η) (pred : ∀ x, M.mem x A → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l)
    (tx : M.mem t X) : ∃ D s f, M.mem D X ∧ M.TransitiveSet D ∧ M.mem t D ∧
      M.mem s η ∧ M.mem f X ∧ M.IsSetInjectionFromTo I f D s := by
  have cx := (ja_value_closed_l K lim.1 lx).1
  have zx := ja_value_ordinals_l K lim.1 lx ζ ze
  obtain_dep ⟨w,wx,pair⟩ := cx.exists_l k .pair tx zx tx
  obtain_dep ⟨b,be,B,lb,wb⟩ := (ja_limit_l K lim lx w).mp wx
  have ob := lim.1.mem be
  have tr := ja_value_trans_l K lb
  have tb := tr w wb t ((pair t).mpr (.inl rfl))
  have zb := tr w wb ζ ((pair ζ).mpr (.inr rfl))
  obtain_dep ⟨d,od,bd⟩ := KP.ordinal_successor_l k ob
  have de := (ht d).mpr ⟨rd_succ_closed_l k cx (ja_value_ordinals_l K lim.1 lx b be) bd,od⟩
  obtain_dep ⟨D,ld⟩ := ja_value_exists_l K A d
  have dx := ja_value_mem_l K de ld lx
  have db := ja_value_mem_l K bd.predecessor_mem lb ld
  obtain_dep ⟨s,sd,read⟩ := ja_ordinal_part_l Z od ld db
  have os : M.IsOrdinal s := KP.ordinal_of_transitive_l k
    (fun x xs y yx => (read y).mpr ⟨tr x ((read x).mp xs).1 y yx,((read x).mp xs).2.mem yx⟩)
    (fun x xs => ((read x).mp xs).2)
  have zs := (read ζ).mpr ⟨zb,lim.1.mem ze⟩
  have ls : M.IsLimitOrdinal s := by
    refine ⟨os,⟨ζ,zs⟩,fun x xs => ?_⟩
    obtain_dep ⟨y,oy,xy⟩ := KP.ordinal_successor_l k (os.mem xs)
    exact ⟨y,(read y).mpr ⟨rd_succ_closed_l k (ja_value_closed_l K ob lb).1
      ((read x).mp xs).1 xy,oy⟩,xy.predecessor_mem⟩
  obtain_dep ⟨r,sr,gen⟩ := Ja_value_d.band_generated_l Z hw ob bd lb od ld os (show Ra_height_d s B from read) sd pred
  obtain_dep ⟨f,fx,inj⟩ := gen.number_l Z hw ls sd od ld lim.1 lx dx
    (fun i ir => ((sr i).mp ir).imp_right (Z.1.eq_of_same_members i s))
  have td := ja_value_trans_l K ld B db t tb
  exact ⟨D,s,f,dx,ja_value_trans_l K ld,td,
    (ht s).mpr ⟨ja_value_trans_l K lx D dx s sd,os⟩,fx,inj⟩

end YesMetaZFC.SetTheory.InnerModel
