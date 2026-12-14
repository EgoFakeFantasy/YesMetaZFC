import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion

/-! # 从 K 内同一编号同时获得整个活层和低部

把层及其测度迹作为两点加入传递载体。关系可直接以 τ 为定义域，
而不是以某个小于 τ 的序数为定义域。这里的正则性只在 K 内使用。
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

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw


local_alias "emb" => (Subtype.val : Core.Domain → M.Domain)
local_alias "w" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : Core.Domain)

theoremₛ dj_window_code_l {t y v : Core.Domain}
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (ty : M.TransitiveSet y.val) (yt : M.mem t.val y.val)
    (vy : M.MemberSubset v.val y.val) (sm : Core.CardinalLessOrEqual J y t)
    (part : Dj_region_d k ω t.val F) (inside : M.MemberSubset F y.val) :
    ∃ S T g, M.IsSetRelationOn I S t.val ∧ Dj_core_d k ω S ∧ Ja_value_d S t.val F ∧
      Wc_map_d t.val S T g ∧ M.mem y.val T ∧ M.mem v.val T := by
  let W := dj_core_zfc_l C hw
  have im := dj_core_inner_l Z ω
  have wo : Core.IsOmega w := dj_core_omega_l Z hw
  have inf : Core.IsInfiniteCardinal J w t :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Wr J (reg.isCardinal.1.transitive w wt)⟩
  obtainₛ B,b := ⟪y ∪ {y}⟫ via Wr
  obtainₛ T,add := ⟪B ∪ {v}⟫ via Wr
  have yT : Core.MemberSubset y T := fun z zy => (add z).mpr (.inl ((b z).mpr (.inl zy)))
  have trans : Core.TransitiveSet T := by
    intro z zt u uz
    rcases (add z).mp zt with zb | rfl
    · rcases (b z).mp zb with zy | rfl
      · exact yT u (ty z.val zy u.val uz)
      · exact yT u uz
    · exact yT u (vy u.val uz)
  have tiny := ZF.infinite_insert_l J Wr wo inf (ZF.infinite_insert_l J Wr wo inf sm b) add
  obtain_dep ⟨a,ca,f,bij⟩ := ZFC.cardinal_rep_l J W T
  obtain_dep ⟨_,small⟩ := tiny
  have eq : a = t := by
    rcases ca.eq_or_mem_of_cardinalLessOrEqual Wr J reg.isCardinal
        (ZF.exists_compositionInjection Wr J bij.1 small) with eq | lt
    · exact eq
    have rev : Core.Equinumerous J a T := ⟨f,bij⟩
    obtain_dep ⟨_,inverse⟩ := rev.symm Wr J
    obtainₛ _,inc := ⟪t ↪ T⟫ using J via Wr, (fun z zt => yT z (ty t.val yt z.val zt))
    exact (ZF.cardinal_not_le_member_l J Wr reg.isCardinal lt
      (ZF.exists_compositionInjection Wr J inc inverse.1)).elim
  subst a
  obtain_dep ⟨S,rel,code⟩ := wc_pullback_l Wr trans bij
  have out : M.IsSetRelationOn I S.val t.val := by
    constructor
    · intro p ps
      obtain_dep ⟨a,b',pair⟩ := rel.1 ⟨p,S.property.transitive_l Z ps⟩ ps
      exact ⟨a.val,b'.val,image_kpair_l (M := Core) (N := M) emb im.full pair⟩
    · intro x z xz
      obtain_dep ⟨u,v',rfl,rfl,uv⟩ := KP.kp_edge_reflect_l l k emb im.inj im.full rel.1 xz
      exact ⟨(rel.2 u v' uv).1,(rel.2 u v' uv).2⟩
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J Wr reg.isCardinal
  have eq : H.val = F := Z.1.eq_of_same_members H.val F (fun x =>
    (dj_region_l Z hw hh x).trans (part x).symm)
  have low : Core.MemberSubset H T :=
    fun x xh => yT x (inside x.val (eq ▸ (show M.mem x.val H.val from xh)))
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l Wr) S t
  have same := dj_window_presentation_l W wo reg wt rel ll code bij.1 hh low
  have raw : Ja_value_d S.val t.val L.val := Ja_value_d.image_l (M := Core) (N := M)
    emb im.inj im.full (A := S) (a := t) (Y := L) ll
  have level : Ja_value_d S.val t.val F := by rw [← eq,← same]; exact raw
  exact ⟨S.val,T.val,f.val,out,S.property,level,wc_image_l Wr.1 Z.1 emb im.inj im.full code,
    (add y).mpr (.inl ((b y).mpr (.inr rfl))),(add v).mpr (.inr rfl)⟩

end YesMetaZFC.SetTheory.InnerModel
