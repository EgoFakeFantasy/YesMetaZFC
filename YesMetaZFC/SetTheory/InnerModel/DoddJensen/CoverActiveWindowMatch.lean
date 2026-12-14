import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveWindowIterate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial

/-! # 同一 club 上定位 η 站的终盘，不越过首缺口

这里没有再迭到更高的共同点。两个本来就在 δ 上的层直接比较，
所以严格分支给出的是原缺口前驱内部的真实对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Ra_first_gap_d.window_match_l
    (gap : Ra_first_gap_d R η E α H L) (ve : M.mem ν η)
    (eh : M.MemberSubset E H) (hcut : Ra_cut_d R H U)
    (ord : M.IsOrdinal c) (lev : Ja_value_d R c T) (cut : Ra_cut_d R T W)
    (least : ¬ Dj_collected_d T ν)
    (agree : ∀ x, M.MemberSubset x ν → (M.mem x T ↔ M.mem x E)) :
    (T = H ∧ W = U ∧ ¬ Dj_collected_d H ν) ∨
      (Dj_initial_d T W H U ∧ M.mem T H ∧ Dj_collected_d H ν) := by
  rcases KP.ordinal_trichotomy_l k ord gap.ordinal with eq | lt | gt
  · subst c
    obtain rfl := ja_value_unique_l K lev gap.level
    exact .inl ⟨rfl,ra_cut_unique_l Z.1 cut hcut,least⟩
  · have th := ja_value_mem_l K lt lev gap.level
    exact .inr ⟨dj_initial_of_cut_l Z ord gap.ordinal (gap.ordinal.transitive _ lt)
      lev gap.level cut hcut,th,T,th,fun x h s => (agree x s).mpr (gap.old ve h (.inl s))⟩
  · have ht := ja_value_mem_l K gt gap.level lev
    exact (least ⟨H,ht,fun x h s => eh x ((agree x s).mp h)⟩).elim

end YesMetaZFC.SetTheory.InnerModel
