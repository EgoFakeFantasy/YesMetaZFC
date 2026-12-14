import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRange

/-! # 在任意实际 Σ₁ 图上解开内部标记 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z




/-- 一次内部试验的末条结论可换为不同种类的集合论义务。 -/
def Dj_window_receipt_d (h : M.Models KP) (ω A Y V d p : M.Domain)
    (accept : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  M.mem p Y ∧ ∀ W, M.mem p W → M.mem A W → Dj_window_test_d h ω d Y W →
    ∀ X F B U, M.TransitiveSet X → Fn0_d W X F →
      (∀ x, M.mem x X → ∃ a, Rd_entry_d a x F) →
      (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (M.mem a b ↔ M.mem x y)) →
      Rd_entry_d A B F → (∀ x, M.mem x U ↔ ∃ y, M.mem y V ∧ Rd_entry_d y x F) →
      accept X B U

theoremₛ dj_window_recover_l (accept : M.Domain → M.Domain → M.Domain → Prop)
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y)
    (stamp : Dj_window_receipt_d k ω A Y V d p accept)
    (sx : Spred_d I c X U R) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (pr : ∃ u, Rd_entry_d u p j) (ba : Rd_entry_d B A j) :
    accept X B U := by
  obtainₛ W, get := ⟪y ∈ Y | ∃ x, rd_entry0_sat_l(x,y,j)⟫
  have read y : M.mem y W ↔ ∃ x, Rd_entry_d x y j :=
    ⟨fun h => ((get y).mp h).2,
     fun ⟨x,h⟩ => (get y).mpr ⟨f.inject.1.output_mem_of_pairMember h,x,h⟩⟩
  have test := f.window_range_test_l Z sy hw ob ly sx amen read
  have graph : Fn0_d X W j := by
    have raw := fn0_of_function_l k f.inject.1
    refine ⟨?_,?_,?_⟩
    · intro a aj
      obtain_dep ⟨x,xx,y,_,q⟩ := raw.1 _ aj
      exact ⟨x,xx,y,(read _).mpr ⟨x,a,q,aj⟩,q⟩
    · intro x xx
      obtain_dep ⟨y,_,xy⟩ := raw.2.1 x xx
      exact ⟨y,(read _).mpr ⟨x,xy⟩,xy⟩
    intro x _ y _ z _ xy xz
    exact f.inject.1.1.2 x y z xy xz
  obtain_dep ⟨F,fn,inv⟩ := fn0_inverse_l k graph f.inject.2 (fun y => (read y).mp)
  refine stamp.2 W ((read p).mpr pr) ((read A).mpr ⟨B,ba⟩) test X F B U tx fn
    ?_ ?_ ((inv A B).mpr ba) ?_
  · intro x xx
    obtain_dep ⟨y,_,xy⟩ := graph.2.1 x xx
    exact ⟨y,(inv _ _).mpr xy⟩
  · intro a b x y ax by'
    exact ((f.s0_l I).mem_l k sx sy ((inv _ _).mp ax) ((inv _ _).mp by')).symm
  intro x
  constructor
  · intro xu
    obtain_dep ⟨y,_,xy⟩ := graph.2.1 x (sx.2.1 x xu)
    exact ⟨y,((f.s0_l I).pred_l k sx sy xy).mp xu,(inv _ _).mpr xy⟩
  rintro ⟨y,yv,yx⟩
  exact ((f.s0_l I).pred_l k sx sy ((inv _ _).mp yx)).mpr yv

end YesMetaZFC.SetTheory.InnerModel
