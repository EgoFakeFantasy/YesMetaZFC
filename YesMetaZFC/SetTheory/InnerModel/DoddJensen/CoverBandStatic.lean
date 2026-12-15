import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandOrdinals

/-! # 保持首槽为被选择项的静参编排 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {n : Nat} {N : Structure.{u}}

theoremₛ Dj_query_d.band_pin_l {P : (Fin (n+1) → N.Domain) → Prop} (h : Dj_query_d N P) :
    ∃ (d : Nat) (ψ : Formula 1 ((n+d)+1)) (τ : Fin d → N.Domain),
      Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧ ∀ (x : Fin n → N.Domain) (y : N.Domain),
        Formula.satisfies ((⟨Fin.addCases x τ,fun _ => Classical.choice N.nonempty⟩ :
          Env N (n+d)).push y) ψ ↔ P (Fin.cases y x) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  let a : Fin (n+1) → Fin ((n+d)+1) :=
    Fin.cases 0 (fun i => (Fin.castAdd d i).succ)
  let b (j : Fin d) := Sum.elim a (fun _ => (Fin.natAdd n j).succ) (σ j)
  let τ (j : Fin d) := Sum.elim (fun _ => Classical.choice N.nonempty) id (σ j)
  refine ⟨d,φ.rename b,τ,hp.bind_l (fun j => Term.bound (b j)),
    (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun j => Term.bound (b j)) (fun _ => rfl) φ).mpr cp,fun x y => ?_⟩
  refine (Formula.satisfies_rename _ b φ).trans ((Formula.closed_env_l φ cp ?_).trans (read (Fin.cases y x)))
  funext j
  dsimp only [Env.reindex,Function.comp_apply,b]
  cases w : σ j with
  | inl i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Fin.addCases x τ (Fin.castAdd d i) = x i
      rw [Fin.addCases_left]
  | inr a =>
    change Fin.addCases x τ (Fin.natAdd n j) = a
    rw [Fin.addCases_right]
    simp only [τ,w,Sum.elim_inr,id_eq]
end YesMetaZFC.SetTheory.InnerModel
