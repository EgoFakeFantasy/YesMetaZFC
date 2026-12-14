import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReceiver

/-! # 两次内部坍塌在公共部上严格逐点相容 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z




theoremₛ Spred_s0map_d.window_extend_l {P l C b m D}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (sm : Spred_d I b B Q D) (sh : Spred_d I l H P C)
    (g : Spred_s0map_d I b D l C m sm.1 sh.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (tb : M.TransitiveSet B)
    (onto : M.IsSetBijectionFromTo I m B W)
    (same : ∀ z, M.mem z Y → (M.mem z W ↔ ∃ x, Rd_entry_d x z j)) :
    ∀ x y, Rd_entry_d x y j → Rd_entry_d x y m := by
  classical
  obtainₛ T, read := ⟪x ∈ X | ∃ y, rd_entry0_sat_l(x,y,j) ∧ ¬ rd_entry0_sat_l(x,y,m)⟫
  intro a z az
  apply Classical.byContradiction
  intro fail
  have bad := (read a).mpr ⟨f.inject.1.input_mem_of_pairMember az,z,az,fail⟩
  obtain_dep ⟨x,xt,min⟩ := KP.mem_minimal_exists_d k ⟨a,bad⟩
  obtain_dep ⟨xx,y,xy,no⟩ := (read x).mp xt
  have yy := f.inject.1.output_mem_of_pairMember xy
  have yw := (same y yy).mpr ⟨x,xy⟩
  obtain_dep ⟨u,ub,uy⟩ := onto.2 y yw
  have agree {v w} (vx : M.mem v x) (vw : Rd_entry_d v w j) : Rd_entry_d v w m := by
    apply Classical.byContradiction
    intro wrong
    exact min v ((read v).mpr ⟨tx x xx v vx,w,vw,wrong⟩) vx
  have e : x = u := by
    apply Z.1.eq_of_same_members
    intro v
    constructor
    · intro vx
      obtain_dep ⟨w,_,vw⟩ := f.inject.1.2.2 v (tx x xx v vx)
      exact (g.mem_l k sm sh (agree vx vw) uy).mpr ((f.mem_l k sx sy vw xy).mp vx)
    · intro vu
      obtain_dep ⟨w,ww,vw⟩ := onto.1.1.2.2 v (tb u ub v vu)
      have wy := (g.mem_l k sm sh vw uy).mp vu
      obtain_dep ⟨v',e⟩ := (same w (ty y yy w wy)).mp ww
      have hx := (f.mem_l k sx sy e xy).mpr wy
      exact g.inject.2 v' v w (agree hx e) vw ▸ hx
  exact no (e.symm ▸ uy)

end YesMetaZFC.SetTheory.InnerModel
