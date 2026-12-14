import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCompareHull

/-! # 两条进入同一结构的 Σ₁ 图的实际分解

在像的包含已证时，逆图的域取较大图的实值域；不要求它满到整个目标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W e P f g D E θ ν p : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Spred_s1map_d.factor_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S) (st : Spred_d I e T W P)
    (a : Spred_s1map_d I c R e P f sx.1 st.1)
    (b : Spred_s1map_d I d S e P g sy.1 st.1)
    (sub : ∀ x t, Rd_entry_d x t f → ∃ y, Rd_entry_d y t g) :
    ∃ j, Spred_s1map_d I c R d S j sx.1 sy.1 ∧
      ∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d x t f ∧ Rd_entry_d y t g := by
  obtainₛ B, range := ⟪ranₛ(g)⟫ via b.inject.1
  have bij : M.IsSetBijectionFromTo I g Y B :=
    ⟨⟨⟨b.inject.1.1,b.inject.1.2.1,fun y hy => (b.inject.1.2.2 y hy).imp fun t h =>
      ⟨(range t).mpr ⟨y,h.2⟩,h.2⟩⟩,b.inject.2⟩,fun t ht =>
        ((range t).mp ht).imp fun y yt => ⟨b.inject.1.input_mem_of_pairMember yt,yt⟩⟩
  obtainₛ inv, rv, spec := ⟪invₛ(g)⟫ via bij
  have fm : M.IsSetFunctionFromTo I f X B :=
    ⟨a.inject.1.1,a.inject.1.2.1,fun x hx => (a.inject.1.2.2 x hx).imp fun t h =>
      ⟨(range t).mpr (sub x t h.2),h.2⟩⟩
  obtainₛ j, fn, law := ⟪inv ∘ f⟫ via fm, rv.1.1
  have graph x y : Rd_entry_d x y j ↔ ∃ t, Rd_entry_d x t f ∧ Rd_entry_d y t g := by
    constructor
    · intro h
      obtain_dep ⟨_,t,xt,ty⟩ := (law x y).mp h
      exact ⟨t,xt,(spec t y).mp ty⟩
    rintro ⟨t,xt,yt⟩
    exact (law x y).mpr ⟨fm.input_mem_of_pairMember xt,t,xt,(spec t y).mpr yt⟩
  refine ⟨j,⟨⟨fn,?_⟩,?_⟩,graph⟩
  · intro x y z xz yz
    obtain_dep ⟨u,xu,zu⟩ := (graph x z).mp xz
    obtain_dep ⟨v,yv,zv⟩ := (graph y z).mp yz
    exact a.inject.2 x y v (b.inject.1.1.2 z u v zu zv ▸ xu) yv
  · intro n q closed sigma ρ τ rep
    have ex i := (graph _ _).mp (rep i)
    let y i := Classical.choose (ex i)
    have pair i := Classical.choose_spec (ex i)
    obtain_dep ⟨t,tt⟩ := st.1.2.1
    let η : Env (smdl_structure_l I (R := P) st.1.2.1) _ :=
      ⟨fun i => ⟨y i,a.inject.1.output_mem_of_pairMember (pair i).1⟩,fun _ => ⟨t,tt⟩⟩
    exact (a.source q closed sigma ρ η (fun i => (pair i).1)).trans
      (b.source q closed sigma τ η (fun i => (pair i).2)).symm

end YesMetaZFC.SetTheory.InnerModel
