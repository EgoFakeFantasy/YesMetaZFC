import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 低域参数表：最后一位由默认参数供给，其余位真在低域 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

theoremₛ Dj_window_syntax_d.unary_l {N : Structure.{u}} {B : N.Domain → Prop} {p : N.Domain}
    {P : (Fin 1 → N.Domain) → Prop} (q : Dj_window_syntax_d N B p P)
    {e : N.Domain} (be : B e) :
    ∃ (d : Nat) (φ : Formula 1 (d+2)) (ρ : Env N (d+1)), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      (∀ j : Fin d, B (ρ.bound j.castSucc)) ∧ ρ.bound (Fin.last d) = p ∧
      ∀ x, Formula.satisfies (ρ.push x) φ ↔ P (fun _ => x) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := q
  let low : Fin 1 ⊕ Option (Subtype B) → Subtype B
    | .inl _ => ⟨e,be⟩
    | .inr .none => ⟨e,be⟩
    | .inr (.some x) => x
  let ρ : Env N (d+1) := ⟨Fin.lastCases p (fun j => (low (σ j)).val),fun _ => p⟩
  let pick (i : Fin d) : Fin 1 ⊕ Option (Subtype B) → Fin (d+2)
    | .inl _ => 0
    | .inr .none => (Fin.last d).succ
    | .inr (.some _) => i.castSucc.succ
  let u : Fin d → Fin (d+2) := fun i => pick i (σ i)
  let v := fun i => Term.bound (u i)
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cp
  refine ⟨d,φ.bind v,ρ,hp.bind_l v,cv,?_,?_,?_⟩
  · intro j
    simpa only [ρ,Fin.lastCases_castSucc] using (low (σ j)).property
  · simp only [ρ,Fin.lastCases_last]
  intro x
  refine (Formula.satisfies_rename _ u φ).trans ((Formula.closed_env_l φ cp ?_).trans (read _))
  funext i
  change (ρ.push x).bound (u i) = Sum.elim _ _ (σ i)
  unfold u
  cases h : σ i with
  | inl => rfl
  | inr t =>
    cases t with
    | none =>
      change ρ.bound (Fin.last d) = p
      simp only [ρ,Fin.lastCases_last]
    | some a =>
      change ρ.bound i.castSucc = a.val
      simp only [ρ,Fin.lastCases_castSucc,h,low]

end YesMetaZFC.SetTheory.InnerModel
