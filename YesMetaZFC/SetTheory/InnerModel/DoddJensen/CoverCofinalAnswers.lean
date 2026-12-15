import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalQueries

/-! # 非唯一名字取唯一截面时的全部实际询问 -/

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


variable (e : Extensional M) in
set_predicate Dj_span_name_d / dj_span_name_m (H D t) in M using e :=
  ⟪∃ u ∈ H, rd_entry0_sat_l(t,u,D) ∧
    ∀ v ∈ H, rd_entry0_sat_l(t,v,D) → esp_eq(v,u)⟫

theoremₛ dj_span_name_l {G : M.Domain → Prop}
    (alg : Rj_algebra_d κ X G) (tr : M.TransitiveSet H)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D)) :
    Rj_rel_d X G (fun t _ => Dj_span_name_d H D t) := by
  have live := board (fun t _ => ∃ u, M.mem u H ∧ Rd_entry_d t u D) (by
    let l : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
    apply (cell.rename_l l).exists_l.iff_l
    intro x
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩,fun ⟨u,uh,h⟩ => ⟨⟨u,uh⟩,h⟩⟩)
  have neq := dj_span_query_ne_l Z src tr
  have bad := board (fun t _ => ∃ u, M.mem u H ∧ ∃ v, M.mem v H ∧
      Rd_entry_d t u D ∧ Rd_entry_d t v D ∧ u ≠ v)
    ((Dj_query_d.span_two_l Z src cell (T := fun u v => u ≠ v) neq).rename_l (fun _ => (0 : Fin 2)))
  apply (live.and_l alg (bad.neg_l alg)).congr_l
  intro t _ _ _
  constructor
  · rintro ⟨⟨u,uh,tu⟩,no⟩
    exact ⟨u,uh,tu,fun v vh tv => Classical.byContradiction fun e =>
      no ⟨v,vh,u,uh,tv,tu,e⟩⟩
  · rintro ⟨u,uh,tu,unique⟩
    refine ⟨⟨u,uh,tu⟩,?_⟩
    rintro ⟨v,vh,w,wh,tv,tw,ne⟩
    exact ne ((unique v vh tv).trans (unique w wh tw).symm)

end YesMetaZFC.SetTheory.InnerModel
