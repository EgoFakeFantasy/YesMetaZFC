import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName

/-! # 把生成区间的最后一点放入参数

临界情形的 Σ₁ 失败点正是 η。用 η+1 作界取得的壳不能直接把名字
存进 Jη；把 η 与旧参数配成单个新参数，再由真实逆坍塌恢复二者。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R α X c E η s : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_generated_d.shift_last_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E) (ex : M.mem η X)
    (es : M.SuccessorOf s η) {u} (gen : Ra_generated_d k ω R X s u) :
    ∃ p, M.mem p X ∧ Ra_generated_d k ω R X η p := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨B,b,L,T,cut,ob,order,sy,old⟩ := gen
  have self : Ra_cut_d R X R := ra_cut_iff_l.mpr fun z =>
    ⟨fun zr => ⟨src.2.1 _ zr,zr⟩,And.right⟩
  have be := ra_cut_unique_l k.1 cut self
  subst B
  have ux := old.1 u ((sy u).mpr (.inr rfl))
  obtain_dep ⟨p,pair⟩ := I.total η u
  have px := cl .opair _ _ _ ex ux ex _ (rd_opair_value_l k.1 pair)
  obtain_dep ⟨U,un,seed⟩ := rd_insert_closed_l k cl ex px
  obtain_dep ⟨H,h⟩ := ra_sw_hull_order_l Z hw ob order (tr _ un)
  have pu := (seed p).mpr (.inr rfl)
  obtain_dep ⟨_,_,_,_,_,_,ly,_,_,emb,onto,_⟩ :=
    h.collapse_l Z hw oa lx ob order src pu
  obtain_dep ⟨_,_,_,_,sy',sx,f⟩ := emb
  obtain_dep ⟨_,_,edge⟩ := onto.2 p (h.1 p pu)
  obtain_dep ⟨_,_,ax,by',_⟩ := (f.s0_l I).kpair_preimage_l k sy' sx
    (ja_value_trans_l K ly) tr edge pair
  have eh := onto.1.1.output_mem_of_pairMember ax
  have uh := onto.1.1.output_mem_of_pairMember by'
  have sub : M.MemberSubset T H := by
    intro x xt
    rcases (sy x).mp xt with xs | rfl
    · rcases (es x).mp xs with xe | eq
      · exact h.1 x ((seed x).mpr (.inl xe))
      · exact (k.1.eq_of_same_members x η eq).symm ▸ eh
    · exact uh
  have eq := k.1.eq_of_same_members X H fun x => ⟨old.2.2 H sub h.2.1 x,h.2.1.1 x⟩
  subst H
  exact ⟨p,px,R,b,L,U,self,ob,order,seed,h⟩

end YesMetaZFC.SetTheory.InnerModel
