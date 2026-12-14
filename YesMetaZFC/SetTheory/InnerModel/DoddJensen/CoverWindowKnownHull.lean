import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowNameClose

/-! # 阶内程序真正覆盖原始双语言 Skolem 壳

这里只要求所选取的低参数集合对原生 rudimentary 运算封闭。不是
直接宣称其高度是投影点，也不要求主谓词属于当前 Jensen 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_sw_hull_d.window_known_l {v}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (sub : M.MemberSubset B X) (cl : Rd_closed_d B) (nb : M.MemberSubset ω B)
    (px : M.mem p X) (tag : KPair_d M p A v)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L)
    (seed : ∀ x, M.mem x T → M.mem x B ∨ x = p)
    (h : Ra_sw_hull_d k ω U X L T H) :
    ∀ x, M.mem x H → Dj_window_known_d k ω c X B p x := by
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨a,ap,aa⟩ := (kpair_union_l M tag A).mpr (.inl rfl)
  obtain_dep ⟨b,bp,vb⟩ := (kpair_union_l M tag v).mpr (.inr rfl)
  have ax := tx a (tx p px a ap) A aa
  have vx := tx b (tx p px b bp) v vb
  have first := dj_window_known_first_l Z sx hw tx sub nb px vx tag
  obtainₛ W, read := ⟪x ∈ X | Dj_window_known_d(ω,c,X,B,p,x)⟫
  have close := dj_window_known_closed_l Z sx hw oa lx amen sub cl nb px ob ord ax first read
  have starts : M.MemberSubset T W := fun x xt =>
    (read x).mpr ⟨h.2.1.1 x (h.1 x xt),dj_window_known_arg_l Z sx hw tx sub nb px (seed x xt)⟩
  exact fun x xh => ((read x).mp (h.2.2 W starts close x xh)).2

end YesMetaZFC.SetTheory.InnerModel
