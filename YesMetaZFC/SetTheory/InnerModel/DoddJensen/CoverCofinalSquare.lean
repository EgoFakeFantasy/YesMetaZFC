import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalRows

/-! # 由源层共尾性把两个目标集合收进一张实际方表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Dj_bounded_map_d.span_entry_l {x y u v}
    (h : Dj_bounded_map_d X Y q) (xu : Rd_entry_d x u q)
    (yv : Rd_entry_d y v q) (ab : Rd_entry_d A B q) :
    Rd_entry_d x y A ↔ Rd_entry_d u v B := by
  let ρ (x y a : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => a)),fun _ => x⟩
  have abs := h.delta (φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2))
    (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs)
    (ρ x y A) (ρ u v B) (Fin.cases xu (Fin.cases yv (fun _ => ab)))
  simp only [rd_entry0_sat_l Z.1] at abs
  exact abs

theoremₛ Dj_bounded_map_d.span_square_l (h : Dj_bounded_map_d X Y q)
    (lx : Ja_value_d R η X) (cl : Rd_closed_d Y)
    (co : Ra_cofinal_d Y q) (ab : Rd_entry_d A B q) (ty : M.mem T Y) :
    ∃ U V, Rd_entry_d U V q ∧ M.MemberSubset A U ∧ M.MemberSubset B V ∧ M.MemberSubset T V := by
  have byy := (h.graph.bound_l ab).2
  obtain_dep ⟨D,dy,pair⟩ := cl.exists_l k .pair byy ty byy
  obtain_dep ⟨i,w,iw,dw⟩ := co D dy
  obtain_dep ⟨a,ax,ta,ia⟩ := ja_transitive_enclosure_l Z lx (h.graph.bound_l iw).1
  obtain_dep ⟨b,_,edge⟩ := h.graph.2.1 a ax
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have move := h.delta (φ := Formula.isTransitive (.newest : Term 1))
    (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
    (ρ a) (ρ b) (fun _ => edge)
  have tb : M.TransitiveSet b := (Formula.satisfies_isTransitive_iff ..).mp
    (move.mp ((Formula.satisfies_isTransitive_iff ..).mpr ta))
  have db := tb w ((h.member_l iw edge).mp ia) D dw
  have bb := tb D db B ((pair B).mpr (.inl rfl))
  have tt := tb D db T ((pair T).mpr (.inr rfl))
  exact ⟨a,b,edge,ta A ((h.member_l ab edge).mpr bb),tb B bb,tb T tt⟩

end YesMetaZFC.SetTheory.InnerModel
