import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFirstMatch
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverGenerated

/-! # 不要求全目标属于 K 的编号回收

沿用 CoverGenerated 的成员矩阵坍塌；这里指定的编号界不需要是承载层的
测度临界点，也不需 CoverObstruction 的严格首漏。只有编号域和对应
成员矩阵要回到 K。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t m H : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ dj_active_number_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
    (ok : M.IsOrdinal κ) (low : ∀ x, M.mem x X → Ra_bounded_d κ x → Dj_core_d k ω x)
    (tu : M.TransitiveSet U) (ux : M.mem U X)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f U κ) :
    Dj_small_d k ω κ U := by
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨C,cx,ran⟩ := cl.exists_l k .range fx fx fx
  have fn := fn0_of_function_l k inj.1
  have fd := fn.retarget_l (C := C) (fun x y xy => (ran y).mpr ⟨x,xy⟩)
  have bij : M.IsSetBijectionFromTo I f U C :=
    ⟨⟨fn0_function_l k fd,inj.2⟩,fun y yd => ((ran y).mp yd).imp fun _ h => ⟨(fn.bound_l h).1,h⟩⟩
  have ck : M.MemberSubset C κ := fun y yd => ((ran y).mp yd).elim fun _ xy => (fn.bound_l xy).2
  obtain_dep ⟨h,hx,b,_⟩ := ja_inverse_bij_l Z oa lx ux cx fx bij
  have fh := fn0_of_function_l k b.1.1
  have ran' : Rd_fun_d .range h h h U := fun x =>
    ⟨fun xu => (b.2 x xu).imp fun _ z => z.2,fun ⟨_,ix⟩ => (fh.bound_l ix).2⟩
  obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l k cl cx cx
  obtain_dep ⟨P,px,pq,edge⟩ := ja_image_edge_l Z oa lx cx hx fh ran' qx sq

  have cc := low C cx (.inl ck)
  have cp := low P px (((ra_bounded_iff_l sq).mpr (.inr pq)).mono_l ck)
  exact dj_core_iso_l Z hw (g := h) ok ck cc cp ⟨tu,fh,b.2,
    fun i _ n _ x _ => b.1.2 i n x,fun _ _ _ _ _ _ _ _ => edge⟩


end YesMetaZFC.SetTheory.InnerModel
