import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanReduct

/-! # 在任意极限窗口内同时容纳底关系和小投影的早层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ σ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ja_value_d.span_carrier_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (te : M.mem θ η) :
    ∃ β B σ, M.mem β η ∧ Ja_value_d R β B ∧ M.mem σ X ∧
      M.IsOrdinalMultiplication I σ ω β ∧ M.IsLimitOrdinal σ ∧ M.mem ζ σ ∧ M.mem θ σ := by
  have cx := (ja_value_closed_l K le.1 lx).1
  have zx := ja_value_ordinals_l K le.1 lx _ ze
  have tx := ja_value_ordinals_l K le.1 lx _ te
  obtain_dep ⟨w,wx,pair⟩ := cx.exists_l k .pair tx zx tx
  obtain_dep ⟨b,be,B,lb,wb⟩ := (ja_limit_l K le lx w).mp wx
  have ob := le.1.mem be
  have bx := ja_value_mem_l K be lb lx
  have tb := ja_value_trans_l K lb
  obtain_dep ⟨s,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
  have os := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) ob mul
  have read := ja_height_l Z hw ob mul lb
  obtain_dep ⟨u,ux,part⟩ := ja_ordinal_part_l Z le.1 lx bx
  have sx : M.mem s X := Z.1.eq_of_same_members u s (fun x => (part x).trans (read x).symm) ▸ ux
  have ts := (read θ).mpr ⟨tb w wb θ ((pair θ).mpr (.inl rfl)),le.1.mem te⟩
  have zs := (read ζ).mpr ⟨tb w wb ζ ((pair ζ).mpr (.inr rfl)),le.1.mem ze⟩
  refine ⟨b,B,s,be,lb,sx,mul,⟨os,⟨ζ,zs⟩,?_⟩,zs,ts⟩
  intro x xs
  obtain_dep ⟨y,oy,xy⟩ := KP.ordinal_successor_l k (os.mem xs)
  exact ⟨y,(read y).mpr ⟨rd_succ_closed_l k (ja_value_closed_l K ob lb).1
    ((read x).mp xs).1 xy,oy⟩,xy.predecessor_mem⟩

end YesMetaZFC.SetTheory.InnerModel
