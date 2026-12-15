import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalBounded
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaSyntax

/-! # 低名的实际存在、歧义和左右有名的二元询问 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ dj_span_query_mem_l (tr : M.TransitiveSet H) :
    Dj_query_d N (n := 2) (fun x => M.mem (x 0).val (x 1).val) := by
  let p : Formula 1 2 := .mem .newest (.bound 1)
  have dp : p.IsDelta0 := .mem ..
  refine ⟨2,pr_base_m p,fun i => .inl i,.bounded (.pure dp),
    pr_base_closed_l p ⟨rfl,rfl⟩,fun x => ?_⟩
  exact (pr_base_sat_l I k src tr _ p dp).trans (Formula.satisfies_mem_iff ..)

theoremₛ dj_span_query_ne_l (tr : M.TransitiveSet H) :
    Dj_query_d N (n := 2) (fun x => (x 0).val ≠ (x 1).val) := by
  let p : Formula 1 2 := .neg (Formula.extensionalEq .newest (.bound 1))
  have dp : p.IsDelta0 := .neg (.atom ..)
  have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  refine ⟨2,pr_base_m p,fun i => .inl i,.bounded (.pure dp),
    pr_base_closed_l p cp,fun x => ?_⟩
  exact (pr_base_sat_l I k src tr _ p dp).trans
    ((Formula.satisfies_neg_iff ..).trans (not_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)))

theoremₛ Dj_query_d.span_two_l
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    {T : M.Domain → M.Domain → Prop}
    (ask : Dj_query_d N (n := 2) (fun x => T (x 0).val (x 1).val)) :
    Dj_query_d N (n := 2) (fun x =>
      ∃ u, M.mem u H ∧ ∃ v, M.mem v H ∧ Rd_entry_d (x 0).val u D ∧ Rd_entry_d (x 1).val v D ∧ T u v) := by
  let l : Fin 2 → Fin 4 := Fin.cases 2 (fun _ => 1)
  let r : Fin 2 → Fin 4 := Fin.cases 3 (fun _ => 0)
  let a : Fin 2 → Fin 4 := Fin.cases 1 (fun _ => 0)
  have d := ((cell.rename_l l).conj_l ((cell.rename_l r).conj_l (ask.rename_l a))).exists_l.exists_l
  apply d.iff_l
  intro x
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u.val,u.property,v.val,v.property,h⟩
  · rintro ⟨u,uh,v,vh,h⟩
    exact ⟨⟨u,uh⟩,⟨v,vh⟩,h⟩

end YesMetaZFC.SetTheory.InnerModel
