import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverOriginNames
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowQuery

/-! # 沿原来的 Σ₁ 图反射低名的唯一性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
  (h : Spred_s1map_d I c R d S j sx.1 sy.1)
local_alias "N" => smdl_structure_l I (R := R) sx.1.2.1
local_alias "D₂" => smdl_structure_l I (R := S) sy.1.2.1

include h

theoremₛ Spred_s1map_d.origin_fixed_l (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (fin : Finite_d I ω t) (fix : ∀ i, M.mem i t → Rd_entry_d i i j) :
    Rd_entry_d t t j := by
  obtain_dep ⟨w,wt⟩ := spred_s1_finite_range_l I Z hw sx sy h tx ty cl fin
    (fun i it => ⟨i,fix i it⟩)
  have e := Z.1.eq_of_same_members w t fun i => by
    constructor
    · intro iw
      obtain_dep ⟨b,_,ib⟩ := h.inject.1.2.2 i (tx w (h.inject.1.input_mem_of_pairMember wt) i iw)
      have bt := ((h.s0_l I).mem_l k sx sy ib wt).mp iw
      exact (h.inject.2 i b b ib (fix b bt)).symm ▸ bt
    · intro it
      exact ((h.s0_l I).mem_l k sx sy (fix i it) wt).mpr it
  exact e ▸ wt

theoremₛ Spred_s1map_d.origin_unique_l {n} {φ : Formula 1 (n+1)}
    (ty : M.TransitiveSet Y) (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env N n) (ζ : Env D₂ n) (par : ∀ i, Rd_entry_d (ξ.bound i).val (ζ.bound i).val j)
    {x y} (xy : Rd_entry_d x y j)
    (read : ∀ a : N.Domain, Formula.satisfies (ξ.push a) φ ↔ a.val = x) :
    ∀ b : D₂.Domain, Formula.satisfies (ζ.push b) φ ↔ b.val = y := by
  let a : N.Domain := ⟨x,h.inject.1.input_mem_of_pairMember xy⟩
  let b : D₂.Domain := ⟨y,h.inject.1.output_mem_of_pairMember xy⟩
  intro z
  constructor
  · intro sat
    let u : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
    let m := fun i => Term.bound (u i)
    let e := Formula.extensionalEq (.newest : Term (n+2)) (.bound 1)
    have guard : Pr_delta_d (.neg (pr_base_m e)) := .neg (.pure (.atom ..))
    obtain ⟨ψ,σ,closed,law⟩ := pr_s1_guard_l.{u} guard
      (pr_base_closed_l e ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩))
      (hp.bind_l m) ((Definitional.Formula.freeClosed_bind_iff_of_closed m (fun _ => rfl) φ).mpr cp)
    have test (w : D₂.Domain) : Formula.satisfies ((ζ.push b).push w) ψ ↔
        w.val ≠ y ∧ Formula.satisfies (ζ.push w) φ := by
      let r := (ζ.push b).push w
      refine (law r).trans (and_congr ?_ ?_)
      · refine (Formula.satisfies_neg_iff ..).trans (not_congr
          ((pr_base_sat_l I k sy ty r e (.atom ..)).trans ?_))
        exact Formula.satisfies_extensionalEq_iff_eq k.1 (pr_env_l I (hs := sy) r) .newest (.bound 1)
      · exact (Formula.satisfies_rename r u φ).trans
          (Formula.closed_env_l φ cp (funext (Fin.cases rfl (fun _ => rfl))))
    apply Classical.byContradiction
    intro ne
    obtain ⟨w,⟨t,tw⟩,ok⟩ := h.window_exists_l Z sx sy σ closed (ζ.push b)
      (Fin.cases ⟨x,xy⟩ (fun i => ⟨_,par i⟩)) ⟨z,(test z).mpr ⟨ne,sat⟩⟩
    have bad := (test w).mp ok
    let v : N.Domain := ⟨t,h.inject.1.input_mem_of_pairMember tw⟩
    have eq := (read v).mp ((h.source φ cp hp (ξ.push v) (ζ.push w) (Fin.cases tw par)).mpr bad.2)
    exact bad.1 (h.inject.1.1.2 x _ _ (eq ▸ tw) xy)
  · intro eq
    exact (h.source φ cp hp (ξ.push a) (ζ.push z) (Fin.cases (eq.symm ▸ xy) par)).mp ((read a).mpr rfl)


end YesMetaZFC.SetTheory.InnerModel
