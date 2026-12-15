import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRead

/-! # 由三槽唯一名称构造真部分名表，允许同一程序在其他行不定或多值 -/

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

theoremₛ Spred_d.span_cells_l (hw : M.IsOmega ω) (th : M.TransitiveSet H)
    (sub : M.MemberSubset X H) (ph : M.mem p H)
    {φ : Formula 1 3} (ds : Pr_sigma1_d φ) (cs : φ.FreeClosed)
    (names : ∀ y, M.mem y H → ∃ t, M.mem t X ∧
      ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = y)) :
    ∃ D, Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y := by
  let σ : Fin 3 → Fin 2 ⊕ N.Domain := fun i =>
    ([Sum.inl 1,Sum.inl 0,Sum.inr ⟨p,ph⟩] : List (Fin 2 ⊕ N.Domain)).get i
  let arg (x : Fin 2 → N.Domain) : Env N 3 :=
    ⟨fun i => Sum.elim x id (σ i),fun _ => Classical.choice N.nonempty⟩
  have query : Dj_query_d N (n := 2) (fun x => Formula.satisfies (arg x) φ) :=
    ⟨3,φ,σ,ds,cs,fun _ => Iff.rfl⟩
  obtain_dep ⟨a,i,s,_,run⟩ := query.binary_code_l Z hw src th
  obtainₛ D, _rel, read := ⟪x,y ∈ H | Ssk_wit_d(ω,c,H,y,a,i,s,x)⟫ using I
  have truth (x : Fin 2 → N.Domain) : Rd_entry_d (x 0).val (x 1).val D ↔ Formula.satisfies (arg x) φ := by
    have r := run (x 1) (x 0)
    have eq : (Fin.cases (x 0) (fun _ => x 1) : Fin 2 → N.Domain) = x :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    rw [eq] at r
    exact (read _ _).trans ⟨fun h => r.mp h.2.2,fun e => ⟨(x 0).property,(x 1).property,r.mpr e⟩⟩
  refine ⟨D,query.iff_l (fun x => (truth x).symm),fun y yh => ?_⟩
  obtain_dep ⟨t,tx,term⟩ := names y yh
  let z (u) (uh : M.mem u H) : Fin 2 → N.Domain := Fin.cases ⟨t,sub _ tx⟩ (fun _ => ⟨u,uh⟩)
  have rule u (uh : M.mem u H) : Rd_entry_d t u D ↔ u = y :=
    (truth (z u uh)).trans (term (arg (z u uh)) rfl rfl)
  exact ⟨t,tx,(rule y yh).mpr rfl,fun u uh => (rule u uh).mp⟩

end YesMetaZFC.SetTheory.InnerModel
