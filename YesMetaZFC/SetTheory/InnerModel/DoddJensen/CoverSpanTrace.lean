import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanAlgebra

/-! # 同高系统将首缺前驱的任意编码送入内部持续图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ dj_flame_trace_l (hw : M.IsOmega ω)
    (alg : Rj_algebra_d κ H (Dj_flame_d k ω H Γ c))
    (te : M.TransitiveSet E) (he : M.MemberSubset H E)
    (tower : H = E ∨ ∃ b U e D g, ∃ top : Spred_d I b E U e,
      Dj_names_d k ω src top D g ∧
      Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val g)) :
    Rj_coded_d H (Dj_flame_d k ω H Γ c) E := by
  have eq : Dj_query_d N (n := 2) (fun x => (x 0).val = (x 1).val) := by
    let p : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    have dp : p.IsDelta0 := .atom ..
    have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    refine ⟨2,pr_base_m p,fun i => .inl i,.bounded (.pure dp),
      pr_base_closed_l p cp,fun x => ?_⟩
    exact (pr_base_sat_l I k src alg.trans _ p dp).trans
      (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  obtain_dep ⟨D,_,read⟩ := Dj_query_d.program_board_l Z src hw alg.trans
    (T := fun x y => x = y) eq
  have cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) :=
    eq.iff_l fun x => (read _ (x 0).property _ (x 1).property).symm
  exact dj_span_up_l Z src alg alg.trans (fun _ h => h) te he
    (fun T q => Dj_query_d.flame_board_l Z src hw alg.trans (T := T) q) cell
    (fun y yh => ⟨y,yh,(read _ yh _ yh).mpr rfl,fun u uh e => ((read _ yh _ uh).mp e).symm⟩)
    tower

end YesMetaZFC.SetTheory.InnerModel
