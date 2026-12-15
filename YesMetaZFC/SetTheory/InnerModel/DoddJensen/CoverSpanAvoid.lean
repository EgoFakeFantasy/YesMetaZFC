import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanImage

/-! # Image names stay single-valued by reflecting a distinct Sigma-one witness -/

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
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include Z


theoremₛ dj_span_avoid_l (th : M.TransitiveSet H) (tl : M.TransitiveSet L)
    (f : Spred_s1map_d I c V d W j src.1 dst.1)
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (p t x : N.Domain) (p' u y : N₂.Domain)
    (pp : Rd_entry_d p.val p'.val j) (tu : Rd_entry_d t.val u.val j)
    (xy : Rd_entry_d x.val y.val j)
    (read : ∀ ξ : Env N 3, (ξ.bound 1).val = t.val → (ξ.bound 2).val = p.val →
      (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x.val)) (z : N₂.Domain) :
    Formula.satisfies (((⟨fun _ => p',fun _ => p'⟩ : Env N₂ 1).push u).push z) φ ↔
      z.val = y.val := by
  let ξ : Env N 3 := ⟨Fin.cases t (Fin.cases p (fun _ => x)),fun _ => p⟩
  let ν : Env N₂ 3 := ⟨Fin.cases u (Fin.cases p' (fun _ => y)),fun _ => p'⟩
  have move : ∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j := by
    exact Fin.cases tu (Fin.cases pp (Fin.cases xy (fun l => l.elim0)))
  constructor
  · intro truth
    apply Classical.byContradiction
    intro ne
    let l : Fin 3 → Fin 4 := Fin.cases 0 (Fin.cases 1 (fun _ => 2))
    let e : Formula 1 4 := .neg (Formula.extensionalEq (.bound 0) (.bound 3))
    have de : e.IsDelta0 := .neg (.atom ..)
    have ce : e.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    have ca := (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun i => Term.bound (l i)) (fun _ => rfl) φ).mpr cp
    obtain ⟨ψ,ds,cc,test⟩ := pr_s1_guard_l.{u} (.pure de) (pr_base_closed_l _ ce)
      (hp.bind_l (fun i => Term.bound (l i))) ca
    have bad : Formula.satisfies ν (.existsE ψ) := by
      refine (Formula.satisfies_exists_iff ..).mpr ⟨z,(test _).mpr ⟨?_,?_⟩⟩
      · rw [pr_base_sat_l I k dst tl _ _ de]
        exact (Formula.satisfies_neg_iff ..).mpr (fun a =>
          ne ((Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mp a))
      · exact (Formula.satisfies_rename _ l φ).mpr
          ((Formula.closed_env_l _ cp (funext (Fin.cases rfl
            (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))).mpr truth)
    obtain ⟨w,hit⟩ := (Formula.satisfies_exists_iff ..).mp
      ((f.source (.existsE ψ) cc (.existsE ds) ξ ν move).mpr bad)
    obtain ⟨guard,hit⟩ := (test _).mp hit
    rw [pr_base_sat_l I k src th _ _ de] at guard
    exact (Formula.satisfies_neg_iff ..).mp guard
      ((Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mpr
        ((read _ rfl rfl).mp ((Formula.satisfies_rename _ l φ).mp hit)))
  · intro eq
    obtain rfl := Subtype.ext eq
    let ρ : Env N 1 := ⟨fun _ => p,fun _ => p⟩
    exact (f.source φ cp hp ((ρ.push t).push x) _
      (Fin.cases xy (Fin.cases tu (Fin.cases pp fun i => i.elim0)))).mp
        ((read _ rfl rfl).mpr rfl)

end YesMetaZFC.SetTheory.InnerModel
