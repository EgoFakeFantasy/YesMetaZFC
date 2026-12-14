import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorReader

/-! # 给定一张同次的主码读式，将新解释送到整个低层长幂

不预设两次坍塌满足交换式。先从低层的二元查询得出
高层代表的截回，再据坍塌相等判据识别目标域与目标谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A A' η L δ Y j β B b Q E γ C c P R G T F U V H m S e W D J :
  M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {low : Spred_d I b B Q E} {high : Spred_d I c C P R}
  {dst : Spred_d I e V S W}
local_alias "N" => smdl_structure_l I (R := R) high.1.2.1
local_alias "M₀" => smdl_structure_l I (R := E) low.1.2.1
local_alias "N₁" => smdl_structure_l I (R := W) dst.1.2.1


variable (lo : Dj_color_table_d k ω κ A L δ Y j low G T F m)
  {m' : M.Domain} (hi : Dj_color_table_d k ω κ A L δ Y j high U V H m')
  (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
  (sub : M.MemberSubset L B) (sk : M.MemberSubset κ B) (bc : M.MemberSubset B C)
  (g : Dj_names_d k ω low high D J)
  (read : Dj_query_d M₀ (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val J))
  (stock : Dj_named_pool_d k ω κ D J C G U)
  (color : Dj_table_color_d δ j U H P S)

include lo hi tb tc sub sk bc g read stock color

theoremₛ Dj_color_table_d.recover_l {B' Q'} (cq : Dj_core_d k ω Q')
    (sb : M.MemberSubset Q' B') (reader : Dj_color_read_d k high dst m' Q B' Q')
    (lev : B = C ∧ B' = V ∨ Rd_entry_d B B' m') :
    Dj_core_d k ω Q' ∧ M.MemberSubset Q' T ∧ Dj_table_color_d δ j G F Q Q' := by
  obtain_dep ⟨u,ug,uid⟩ := lo.id
  have inc := lo.real.native_include_l Z (src := low) lo.pick lo.trc sub sk ug uid lo.main
    g.fn g.sub bc g.onto read stock lo.core
  have clip h (hu : M.mem h U) := lo.real.native_clip_l Z (src := low) lo.pick lo.trc
    sub sk ug uid lo.main g.fn g.sub read stock hu
  have eq := lo.real.clip_target_l Z hi.real inc clip tb hi.main lev
  obtain rfl := eq
  exact ⟨cq,sb,reader.realize_l Z lo.real hi inc clip tb tc (fun _ xl => bc _ (sub _ xl))
    (fun _ xk => bc _ (sk _ xk)) color⟩

end YesMetaZFC.SetTheory.InnerModel
