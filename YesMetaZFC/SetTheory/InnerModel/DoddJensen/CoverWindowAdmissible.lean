import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPart

/-! # 正则基数处无界关系层的可容许性

任一元素的遗传大小严格小于 τ，故用 τ 的正则性对这个元素上的实际
有界式见证作收集。把参数层重新构造在此模型内，即可回收任意层内
参数所生成的 H(τ) 成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_window_admissible_l (reg : M.IsRegularCardinal I τ) (wt : M.mem ω τ)
    (rel : M.IsSetRelationOn I R τ) (lx : Ja_value_d R τ X)
    (ne : Nonempty {x // M.mem x X}) : (rt_model_l X ne).Models KPi := by
  have lim := reg.isLimitOrdinal
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K lim.1 lx).1
  apply rt_model_admissible_l Z hw tr (ja_value_ordinals_l K lim.1 lx ω wt) ne
  · exact fun hx hy => cl.exists_l k .pair hx hy hx
  · exact fun hx => cl.exists_l k .union hx hx hx
  · exact fun {_} hx {_} φ ρ => ja_separation_l Z lim.1 lx hx φ ρ
  · intro x xx n φ ρ _ total
    obtain_dep ⟨F,hh⟩ := ZF.h_exists_l I Z reg.isCardinal
    have xf := dj_window_part_l C hw lim wt hh rel lx x xx
    obtain_dep ⟨μ,mt,sm⟩ := ZF.hmem_size_l I Z ((hh x).mp xf)
    have hi : Ra_high_d k μ R τ X := ⟨lim,Fc_high_d.of_bound_l I lim
      (fun _ sub => ZF.small_subset_bounded_l I Z reg sub mt),lx⟩
    obtain_dep ⟨T,tx,_,all⟩ := hi.collect_l C (lim.1.mem mt) sm φ.toBinarySchema ρ total
    exact ⟨T,tx,all⟩

theoremₛ dj_window_absorb_l {x} (reg : M.IsRegularCardinal I τ) (wt : M.mem ω τ)
    (rel : M.IsSetRelationOn I R τ) (lx : Ja_value_d R τ X)
    (sx : M.mem S X) (hx : Hmem_d I τ x) (build : Ja_member_d S x) : M.mem x X := by
  have lim := reg.isLimitOrdinal
  obtain_dep ⟨F,hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  have hs := (hh S).mp (dj_window_part_l C hw lim wt hh rel lx S sx)
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K S τ
  have xy := (ja_predicate_bound_l C hw wt reg.isCardinal hs ly).mpr ⟨hx,build⟩
  obtain_dep ⟨a,at',T,lt,xt⟩ := (ja_limit_l K lim ly x).mp xy
  have ax := ja_value_ordinals_l K lim.1 lx a at'
  have tr := ja_value_trans_l K lx
  let ne : Nonempty {z // M.mem z X} := ⟨⟨S,sx⟩⟩
  let N := rt_model_l X ne
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l (dj_window_admissible_l C hw reg wt rel lx ne)
    ⟨S,sx⟩ ⟨a,ax⟩
  have image : Ja_value_d S a U.val := Ja_value_d.image_l (M := N) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne)
    (A := ⟨S,sx⟩) (a := ⟨a,ax⟩) (Y := U) lu
  exact tr T ((ja_value_unique_l K image lt) ▸ U.property) x xt

end YesMetaZFC.SetTheory.InnerModel
