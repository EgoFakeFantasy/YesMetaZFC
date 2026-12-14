import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFactor

/-! # 小生成鼠的像只需在种子上检查包含

较大图的值域是规范闭壳。沿第一张图取实际原像，再用极小性；
全域包含是结论而非输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W e P f g D E θ ν p : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Spred_s1_emb_d.factor_hull_l
    (hw : M.IsOmega ω) (dx : Dj_stage_d D X U)
    (gen : Dj_gen1_d k ω D X U ν p) (model : Dj_mouse1_d k ω E Y V)
    (tt : Dj_stage_d θ T W)
    (a : Spred_s1_emb_d I X U T W f) (b : Spred_s1_emb_d I Y V T W g)
    (seed : ∀ x, M.mem x ν ∨ x = p → ∀ t, Rd_entry_d x t f → ∃ y, Rd_entry_d y t g) :
    ∃ j, Spred_s1_emb_d I X U Y V j ∧
      ∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d x t f ∧ Rd_entry_d y t g := by
  obtain_dep ⟨c,R,e,P,sx,st,inj⟩ := a
  obtain_dep ⟨d,S,e',P',sy,st',inc⟩ := b
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 st st'
  obtain_dep ⟨_,oa,lx⟩ := dx.level
  obtain_dep ⟨_,ob,ly⟩ := (model.2.1.stage_l Z).level
  obtain_dep ⟨_,ot,lt⟩ := tt.level
  obtain_dep ⟨A,α,L,K₀,cut,oα,ord,labels,hull⟩ := gen.2.2.2
  obtain_dep ⟨_,_,_,_,_,B,β,J,_,trace,oβ,order,_,full⟩ := model.2.2.2
  have aa : A = U := ra_cut_unique_l Z.1 cut
    ⟨fun x h => ⟨sx.2.1 x h,h⟩,fun _ _ h => h⟩
  have bb : B = V := ra_cut_unique_l Z.1 trace
    ⟨fun x h => ⟨sy.2.1 x h,h⟩,fun _ _ h => h⟩
  subst A B
  obtain_dep ⟨τ,N,oτ,target⟩ := ja_order_rep_l Z ot lt
  obtainₛ C, range := ⟪ranₛ(g)⟫ via inc.inject.1
  have im t : M.mem t C ↔ ∃ y, M.mem y Y ∧ Rd_entry_d y t g :=
    (range t).trans (exists_congr fun _ => ⟨fun h => ⟨inc.inject.1.input_mem_of_pairMember h,h⟩,And.right⟩)
  have out := full.2.1.image_l Z hw ob ly ot lt oβ order oτ target sy st inc im
  obtainₛ F, pF := ⟪x ∈ X | ∃ t ∈ C, rd_entry0_sat_l(x, t, f)⟫
  have pre x : M.mem x F ↔ ∃ t, M.mem t C ∧ Rd_entry_d x t f :=
    (pF x).trans ⟨And.right,fun h => h.elim fun _ h => ⟨inj.inject.1.input_mem_of_pairMember h.2,⟨_,h⟩⟩⟩
  have back := out.preimage_l Z hw oa lx ot lt oα ord oτ target sx st inj pre
  have initial : M.MemberSubset K₀ F := by
    intro x hx
    obtain_dep ⟨t,_,xt⟩ := inj.inject.1.2.2 _ (hull.1 x hx)
    exact (pre x).mpr ⟨t,(range t).mpr (seed x ((labels x).mp hx) t xt),xt⟩
  have all := hull.2.2 F initial back
  have sub x t (xt : Rd_entry_d x t f) : ∃ y, Rd_entry_d y t g := by
    obtain_dep ⟨u,uc,xu⟩ := (pre x).mp (all x (inj.inject.1.input_mem_of_pairMember xt))
    exact (range t).mp (inj.inject.1.1.2 _ _ _ xu xt ▸ uc)
  obtain_dep ⟨j,elem,graph⟩ := inj.factor_l Z sx sy st inc sub
  exact ⟨j,⟨c,R,d,S,sx,sy,elem⟩,graph⟩

end YesMetaZFC.SetTheory.InnerModel
