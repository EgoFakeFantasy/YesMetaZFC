import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStatic

/-! # 有界图反读落在目标高度以下的内部有限名

反向只需受限单射，不把内部有限看作外部有限。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Spred_s0map_d.window_reverse_finite_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (hx : M.MemberSubset X Y) (ht : Ra_height_d θ Y) (ab : Rd_entry_d A B j)
    (fin : Finite_d I ω B) (low : M.MemberSubset B θ) :
    Finite_d I ω A ∧ M.MemberSubset A θ := by
  have sub := tx A (f.inject.1.input_mem_of_pairMember ab)
  obtainₛ F, read := ⟪z ∈ j | ∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(z,a,b)⟫
  have back a b (t : Rd_entry_d a b F) : Rd_entry_d a b j := by
    obtain_dep ⟨z,tag,zf⟩ := t
    exact ⟨z,tag,((read z).mp zf).1⟩
  have fn : Fn0_d A B F := by
    refine ⟨fun z hz => ((read z).mp hz).2,?_,?_⟩
    · intro a ha
      obtain_dep ⟨b,_,e⟩ := f.inject.1.2.2 a (sub a ha)
      have hb := (f.mem_l k sx sy e ab).mp ha
      obtain_dep ⟨z,tag,zj⟩ := e
      exact ⟨b,hb,z,tag,(read z).mpr ⟨zj,a,ha,b,hb,tag⟩⟩
    · exact fun a _ b _ v _ p q => f.inject.1.1.2 a b v (back _ _ p) (back _ _ q)
  have inj : M.IsSetInjectionFromTo I F A B :=
    ⟨fn0_function_l k fn,fun a b z p q => f.inject.2 a b z (back _ _ p) (back _ _ q)⟩
  obtain_dep ⟨n,nw,r,h⟩ := fin
  refine ⟨⟨n,nw,ZF.exists_compositionInjection Z I inj h⟩,?_⟩
  intro a ha
  obtain_dep ⟨b,hb,e⟩ := fn.2.1 a ha
  exact (ht a).mpr ⟨hx a (sub a ha),
    (f.ordinal_l k sx sy tx ty (back a b e)).mpr ((ht b).mp (low b hb)).2⟩


end YesMetaZFC.SetTheory.InnerModel
