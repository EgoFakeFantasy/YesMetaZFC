import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandUnbounded

/-! # 将不活动行与命中行的读名分支并成单个正程序 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

private theoremₛ dj_band_or0_l {n} {a φ : Formula 1 n} (ha : Pr_delta_d a) (ca : a.FreeClosed)
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) : ∃ ψ : Formula 1 n, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ ψ ↔ Formula.satisfies ρ a ∨ Formula.satisfies ρ φ := by
  induction hf with
  | bounded h => exact ⟨.disj a _,.bounded (.disj ha h),⟨ca,cf⟩,fun _ => Formula.satisfies_disj_iff ..⟩
  | @existsE n φ h ih =>
    obtain ⟨ψ,hψ,cψ,read⟩ := ih (a := a.weaken) (ha.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken a).mpr ca) cf
    refine ⟨.existsE ψ,.existsE hψ,cψ,fun ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have eq x : Formula.satisfies (ρ.push x) ψ ↔
        Formula.satisfies ρ a ∨ Formula.satisfies (ρ.push x) φ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    refine ⟨fun ⟨x,hx⟩ => ((eq x).mp hx).imp_right (fun t => ⟨x,t⟩),?_⟩
    rintro (t|⟨x,t⟩)
    · exact ⟨ρ.free 0,(eq _).mpr (.inl t)⟩
    · exact ⟨x,(eq _).mpr (.inr t)⟩

private theoremₛ dj_band_or_l {n} {φ ψ : Formula 1 n}
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) (hg : Pr_sigma1_d ψ) (cg : ψ.FreeClosed) :
    ∃ θ : Formula 1 n, Pr_sigma1_d θ ∧ θ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ θ ↔
        Formula.satisfies ρ φ ∨ Formula.satisfies ρ ψ := by
  induction hf with
  | bounded h => exact dj_band_or0_l h cf hg cg
  | @existsE n φ h ih =>
    obtain ⟨θ,d,c,read⟩ := ih cf (ψ := ψ.weaken) (hg.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken ψ).mpr cg)
    refine ⟨.existsE θ,.existsE d,c,fun ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have eq x : Formula.satisfies (ρ.push x) θ ↔ Formula.satisfies (ρ.push x) φ ∨
        Formula.satisfies ρ ψ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    refine ⟨fun ⟨x,hx⟩ => ((eq x).mp hx).imp_left (fun t => ⟨x,t⟩),?_⟩
    rintro (⟨x,t⟩|t)
    · exact ⟨x,(eq _).mpr (.inl t)⟩
    · exact ⟨ρ.free 0,(eq _).mpr (.inr t)⟩

variable {N : Structure.{u}} {n : Nat} {P Q : (Fin n → N.Domain) → Prop}
theoremₛ Dj_query_d.band_either_l (h : Dj_query_d N P) (g : Dj_query_d N Q) :
    Dj_query_d N (fun x => P x ∨ Q x) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  obtain ⟨b,ψ,τ,hq,cq,test⟩ := g
  let w : Fin (a+b) → Fin n ⊕ N.Domain := Fin.addCases (motive := fun _ => Fin n ⊕ N.Domain) σ τ
  let u := fun i : Fin a => Term.bound (Fin.castAdd b i)
  let v := fun i : Fin b => Term.bound (Fin.natAdd a i)
  have cu := (Definitional.Formula.freeClosed_bind_iff_of_closed u (fun _ => rfl) φ).mpr cp
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) ψ).mpr cq
  obtain ⟨θ,d,c,run⟩ := dj_band_or_l.{u} (hp.bind_l u) cu (hq.bind_l v) cv
  refine ⟨a+b,θ,w,d,c,fun x => ?_⟩
  rw [run]
  apply or_congr
  · refine (Formula.satisfies_rename _ (Fin.castAdd b) φ).trans ((Formula.closed_env_l φ cp ?_).trans (read x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_left]
  · refine (Formula.satisfies_rename _ (Fin.natAdd a) ψ).trans ((Formula.closed_env_l ψ cq ?_).trans (test x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_right]


end YesMetaZFC.SetTheory.InnerModel
