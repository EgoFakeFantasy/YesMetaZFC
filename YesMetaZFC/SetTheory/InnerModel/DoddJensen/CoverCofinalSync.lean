import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalSquare

/-! # 可在内模型的任一小窗读回的二元关系，不要求整张目标表属于该窗 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (e : Extensional M) in
set_predicate Dj_span_pair_d / dj_span_pair_m (q P Q) in M using e :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,q) → ∃ U V, rd_entry0_sat_l(U,V,q) ∧
    (∀ x ∈ a, ∀ y ∈ a, rd_entry0_sat_l(x,y,U) ↔ rd_entry0_sat_l(x,y,P)) ∧
    (∀ x ∈ b, ∀ y ∈ b, rd_entry0_sat_l(x,y,V) ↔ rd_entry0_sat_l(x,y,Q))⟫

variable (p : M.Models KP) in
set_predicate Dj_span_sync_d / dj_span_sync_m (ω q P) in M using p,p.1 :=
  ⟪∃ Q, Dj_core_d(ω,Q) ∧ Dj_span_pair_d(q,P,Q)⟫

theoremₛ Dj_span_pair_d.span_eval_l {P x y v}
    (s : Dj_span_pair_d q P Q) (h : Dj_bounded_map_d X Y q) (cl : Rd_closed_d X)
    (xu : Rd_entry_d x u q) (yv : Rd_entry_d y v q) :
    Rd_entry_d x y P ↔ Rd_entry_d u v Q := by
  have xx := (h.graph.bound_l xu).1
  obtain_dep ⟨a,ax,pair⟩ := cl.exists_l k .pair xx (h.graph.bound_l yv).1 xx
  have xa := (pair x).mpr (.inl rfl)
  have ya := (pair y).mpr (.inr rfl)
  obtain_dep ⟨b,_,ab⟩ := h.graph.2.1 a ax
  obtain_dep ⟨U,V,uv,low,high⟩ := s a b ab
  exact (low x xa y ya).symm.trans ((h.span_entry_l Z xu yv uv).trans
    (high u ((h.member_l xu ab).mp xa) v ((h.member_l yv ab).mp ya)))

end YesMetaZFC.SetTheory.InnerModel
