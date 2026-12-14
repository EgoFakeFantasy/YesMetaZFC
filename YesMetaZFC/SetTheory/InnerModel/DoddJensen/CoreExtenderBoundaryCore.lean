import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderBoundary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHull

/-! # 把迭代窗从核心模型搬到背景

只转移历史、逐点约束和原有的内部单射。推论特别适用于 K 内的
首次完整低部层，并不假定 K 与背景对后继基数的计算相同。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

theoremₛ Dj_boundaries_d.image_l {N : Structure.{v}} (l : N.Models KP) (k : M.Models KP)
    (ι : N.Domain → M.Domain) (ii : Function.Injective ι)
    (full : ∀ a y, M.mem y (ι a) ↔ ∃ b, N.mem b a ∧ ι b = y)
    {t B : N.Domain} (s : Dj_boundaries_d l t B) : Dj_boundaries_d k (ι t) (ι B) := by
  have entry {g i j : N.Domain} := (image_entry_iff_l ι ii full (KP.exists_pair l) k.1 i j g).mp
  intro y yb
  obtain_dep ⟨z,hz,rfl⟩ := (full B y).mp yb
  obtain_dep ⟨G,H,⟨D,X,U,α,L,Q,V,A,W,c,R,h,st,ab,za,μ,mt,f,inj⟩,early⟩ := s z hz
  refine ⟨ι G,ι H,⟨ι D,ι X,ι U,ι α,ι L,ι Q,ι V,ι A,ι W,ι c,ι R,
    (dj_history0_iff_l k).mpr (((dj_history0_iff_l l).mp h).image_l l k ι ii full),
    ⟨entry st.1,entry st.2.1,entry st.2.2.1,
      (smdl0_iff_l k).mpr (image_smdl_l ι ii full l k ((smdl0_iff_l l).mp st.2.2.2))⟩,
    KP.kp_sub_image_l ι full ab,(image_member_l ι ii full).mpr za,ι μ,
    (image_member_l ι ii full).mpr mt,ι f,KP.kp_injection_image_l l k ι ii full inj⟩,?_⟩
  intro i id'
  obtain_dep ⟨b,bt,rfl⟩ := (full t i).mp id'
  obtain_dep ⟨a,at',ba,sub⟩ := early b bt
  exact ⟨ι a,(image_member_l ι ii full).mpr at',entry ba,KP.kp_sub_image_l ι full sub⟩

variable (Z : M.Models ZF) {ω : M.Domain}
local_alias "D" => dj_core_model_l Z ω

theoremₛ Dj_boundaries_d.core_l {l : D.Models KP} {δ B : D.Domain}
    (windows : Dj_boundaries_d l δ B) :
    Dj_boundaries_d (ZF.modelsKP Z) δ.val B.val := by
  have im := dj_core_inner_l Z ω
  exact windows.image_l l (ZF.modelsKP Z) Subtype.val im.inj im.full

end YesMetaZFC.SetTheory.InnerModel
