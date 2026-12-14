import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 覆盖用的全高度关系：真初段的遗传小性

基关系 R 在 τ 上可以无界。对 a < τ，先在 H(τ) 内构造以小参数为基的
同指数层。两层具有完全相同的序数截面，故把 R 限到小层的平方内已足够；
不需要把整个 R 当作 H(τ) 的成员。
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

theoremₛ dj_hered_inner_level_l (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ)
    (hh : H_d I τ F) (at' : M.mem α τ) (rf : M.mem R F) (lx : Ja_value_d R α X) :
    M.mem X F := by
  have af := ZF.h_ordinal_l I Z lim hh at'
  let ne : Nonempty {x // M.mem x F} := ⟨⟨R,rf⟩⟩
  let N := rt_model_l F ne
  obtain_dep ⟨T,lt⟩ := ja_value_exists_l (rt_h_kpi_l C hw lim wt hh ne) ⟨R,rf⟩ ⟨α,af⟩
  have image : Ja_value_d R α T.val := Ja_value_d.image_l (M := N) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l (ZF.h_transitive_l I Z hh) ne)
    (A := ⟨R,rf⟩) (a := ⟨α,af⟩) (Y := T) lt
  exact (ja_value_unique_l K image lx) ▸ T.property

theoremₛ dj_window_hered_l (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ)
    (hh : H_d I τ F) (rel : M.IsSetRelationOn I R τ) (at' : M.mem α τ)
    (lx : Ja_value_d R α X) : M.mem X F := by
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K ω α
  have yf := dj_hered_inner_level_l C hw lim wt hh at' (ZF.h_ordinal_l I Z lim hh wt) ly
  have oa := lim.1.mem at'
  obtain_dep ⟨δ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  have ord i (ix : M.mem i X) (it : M.mem i τ) : M.mem i Y :=
    ((ja_height_l Z hw oa mul ly i).mp
      ((ja_height_l Z hw oa mul lx i).mpr ⟨ix,lim.1.mem it⟩)).1
  obtainₛ P,prod := ⟪Y ×ₖ Y⟫
  obtain_dep ⟨S,cut⟩ := ra_cut_exists_l k R P
  have sf := ZF.h_subsets_l I Z lim hh (ZF.h_product_limit_l Z hw lim wt hh yf yf prod)
    S (fun z zs => (cut.1 z zs).1)
  refine dj_hered_inner_level_l C hw lim wt hh at' sf (ja_value_congr_l K oa lx ?_)
  intro z zx
  refine ⟨fun zr => cut.2 z ?_ zr,fun zs => (cut.1 z zs).2⟩
  obtain_dep ⟨u,v,uv⟩ := rel.1 z zr
  obtain ⟨ut,vt⟩ := rel.2 u v ⟨z,uv,zr⟩
  obtain ⟨ux,vx⟩ := uv.mem_l M (ja_value_trans_l K lx) zx
  exact (prod z).mpr ⟨u,ord u ux ut,v,ord v vx vt,uv⟩

theoremₛ dj_window_part_l (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ)
    (hh : H_d I τ F) (rel : M.IsSetRelationOn I R τ) (lx : Ja_value_d R τ X) :
    M.MemberSubset X F := by
  intro x xx
  obtain_dep ⟨a,at',T,lt,xt⟩ := (ja_limit_l K lim lx x).mp xx
  exact ZF.h_transitive_l I Z hh T (dj_window_hered_l C hw lim wt hh rel at' lt) x xt

end YesMetaZFC.SetTheory.InnerModel
