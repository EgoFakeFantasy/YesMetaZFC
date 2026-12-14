import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowClosure

/-! # 传递解释与低层参数反读

从内模型的逐步产生记录证明外部的最小性；不能只把某一内模型的
全称最小性直接换域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M N : Structure.{u}}

theoremₛ Ra_sw_hull_d.window_absolute_l
    (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω A C L T H} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H)
    (run : Ra_sw_run_d (ZF.modelsKP Z) ω A C L T H) :
    Ra_sw_hull_d (ZF.modelsKP W) (e ω) (e A) (e C) (e L) (e T) (e H) := by
  let k := ZF.modelsKP Z
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  refine ⟨KP.kp_sub_image_l e full h.1,
    ⟨KP.kp_sub_image_l e full h.2.1.1,?_⟩,run.minimal_l k W e ei full hw hw'⟩
  intro u hu a n F r hF i hi b hb s fs x hx val
  obtain_dep ⟨y,⟨v,hv,a₀,n₀,F₀,r₀,hF₀,i₀,hi₀,b₀,hb₀,s₀,fs₀,hy,hy'⟩,rfl⟩ :=
    (ra_sw_value_image_l Z W e ei full hw hw' x).mp
      ⟨u,hu,a,n,F,r,hF,i,hi,b,hb,s,fs,hx,val⟩
  exact mem.mpr (h.2.1.2 v hv a₀ n₀ F₀ r₀ hF₀ i₀ hi₀ b₀ hb₀ s₀ fs₀ y hy hy')

theoremₛ dj_window_reflect_l
    (Z : M.Models ZF) (W : N.Models ZF) {e : N.Domain → M.Domain}
    (im : Im_d (M := M) (N := N) e) {o a v p : N.Domain} {β Y L H}
    (ho : N.IsOmega o) (hw : M.IsOmega (e o)) (ob : M.IsOrdinal β)
    (ord : Ra_order_value_d (e a) β Y L)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) (e o) (e v) Y L (e p) H) :
    ∃ G, e G = H := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  obtain_dep ⟨b,rfl⟩ := im.ord β ob
  have ob' := (KP.kp_ord_image_l l k e im.inj im.full).mpr ob
  obtain_dep ⟨B,R,order⟩ := ra_order_value_exists_l (ZF.models_kpi_l W) a b
  obtain ⟨rfl,rfl⟩ := ra_order_value_unique_l (ZF.models_kpi_l Z)
    (order.image_l e im.inj im.full) ord
  have sub : N.MemberSubset p B := fun x xp =>
    im.mem_l.mp (h.2.1.1 (e x) (h.1 (e x) (im.mem_l.mpr xp)))
  obtain_dep ⟨G,cl⟩ := dj_window_kernel_l W o v R sub
  obtain_dep ⟨_,_,_,_,run⟩ := cl.window_run_l W ho ob' order
  have out := cl.window_absolute_l W Z e im.inj im.full ho hw run
  exact ⟨G,out.unique_l k h⟩

end YesMetaZFC.SetTheory.InnerModel
