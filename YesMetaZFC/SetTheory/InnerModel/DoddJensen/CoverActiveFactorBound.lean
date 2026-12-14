import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFactorHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalHull

/-! # 可迭代目标中低序数像的 K 内承载

不预设原目标或其活跃谓词属于 K。第二次凝聚选取高于全部所需像的
单个低序数界，再把规范壳分解到所得鼠上。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W e P f g D E θ ν p : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Spred_s1_emb_d.factor_bound_l {η γ}
    (hw : M.IsOmega ω) (dx : Dj_stage_d D X U) (gen : Dj_gen1_d k ω D X U ν p)
    (it : Dj_iterable_d k θ T W) (a : Spred_s1_emb_d I X U T W f)
    (ve : M.mem ν η) (eg : Rd_entry_d η γ f) (gt : M.mem γ θ) :
    ∃ E Y V j, Dj_mouse1_d k ω E Y V ∧ Dj_core_d k ω V ∧
      Spred_s1_emb_d I X U Y V j ∧
      ∀ x, M.mem x η → ∀ y, Rd_entry_d x y f → Rd_entry_d x y j := by
  obtain_dep ⟨c,R,e,P,sx,st,h⟩ := a
  obtain_dep ⟨q,qt,pq⟩ := h.inject.1.2.2 p gen.parameter_mem_l
  obtain_dep ⟨E,Y,V,g,e',B,P',d,S,mouse,_,_,st',sy,map,⟨y,yq⟩,fix⟩ :=
    it.name_core_l Z hw gt qt
  have eq : B = W := ra_cut_unique_l Z.1 st'.1
    ⟨fun x hx => ⟨st.2.1 x hx,hx⟩,fun _ _ hx => hx⟩
  subst B
  have ff : Spred_s1_emb_d I X U T W f := ⟨c,R,e,P,sx,st,h⟩
  have gg : Spred_s1_emb_d I Y V T W g := ⟨d,S,e',P',sy.2,st'.2,map⟩
  have low x (xe : M.mem x η) t (xt : Rd_entry_d x t f) : Rd_entry_d t t g :=
    fix t (.inl (((h.s0_l I).mem_l k sx st xt eg).mp xe))
  have oe := ((h.s0_l I).ordinal_l k sx st
    (dx.level.elim fun _ hX => ja_value_trans_l K hX.2)
    ((it.stage_l Z).level.elim fun _ hT => ja_value_trans_l K hT.2) eg).mpr
      ((it.stage_l Z).ordinal.mem gt)
  have seed x (hx : M.mem x ν ∨ x = p) t (xt : Rd_entry_d x t f) : ∃ z, Rd_entry_d z t g := by
    rcases hx with xv | rfl
    · exact ⟨t,low x (oe.transitive ν ve x xv) t xt⟩
    · exact ⟨y,h.inject.1.1.2 _ _ _ pq xt ▸ yq⟩
  obtain_dep ⟨j,jj,graph⟩ := ff.factor_hull_l Z hw dx gen mouse (it.stage_l Z) gg seed
  obtain_dep ⟨s,code⟩ := pc_triple_exists_l k E Y V
  have cv : Dj_core_d k ω V := dj_core_of_single_l Z
    (.inr ⟨s,⟨E,Y,V,code,mouse⟩,(Dj_mouse_construct_d.coordinates_l Z code).2.2⟩)
  exact ⟨E,Y,V,j,mouse,cv,jj,fun x xe u xu => (graph _ _).mpr ⟨u,xu,low _ xe _ xu⟩⟩

end YesMetaZFC.SetTheory.InnerModel
