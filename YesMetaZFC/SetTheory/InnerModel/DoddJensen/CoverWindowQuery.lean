import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowMarks

/-! # 任一带静参的 Σ₁ 查询，在命中预置标记的像上有见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


omit Z in
theoremₛ Dj_query_d.window_expose_l {N : Structure.{u}} {n}
    {U : (Fin (n+1) → N.Domain) → Prop} (h : Dj_query_d N U) :
    ∃ (a : Nat) (φ : Formula 1 (a+1)) (w : Fin a → Fin n ⊕ N.Domain),
      Pr_sigma1_d φ ∧ φ.FreeClosed ∧ ∀ x : Fin n → N.Domain, ∀ y : N.Domain,
      Formula.satisfies ((⟨fun i => Sum.elim x id (w i),fun _ =>
        Classical.choice N.nonempty⟩ : Env N a).push y) φ ↔ U (Fin.cases y x) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  let w : Fin a → Fin n ⊕ N.Domain := fun i =>
    Sum.elim (Fin.cases (Sum.inr (Classical.choice N.nonempty)) Sum.inl) Sum.inr (σ i)
  let u : Fin a → Fin (a+1) := fun i =>
    Sum.elim (Fin.cases 0 (fun _ => i.succ)) (fun _ => i.succ) (σ i)
  let v := fun i => Term.bound (u i)
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cp
  refine ⟨a,φ.bind v,w,hp.bind_l v,cv,fun x y => ?_⟩
  refine (Formula.satisfies_rename _ u φ).trans ((Formula.closed_env_l φ cp ?_).trans (read _))
  funext i
  change (Env.push _ _).bound (u i) = Sum.elim _ _ (σ i)
  dsimp [u,Env.push,w]
  cases hs : σ i with
  | inr z =>
    change Sum.elim x id (Sum.elim _ _ (σ i)) = z
    rw [hs]
    rfl
  | inl j =>
    revert hs
    refine Fin.cases (fun _ => rfl) (fun l h => ?_) j
    change Sum.elim x id (Sum.elim _ _ (σ i)) = x l
    rw [h]
    rfl

theoremₛ Spred_s1map_d.window_exists_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) sy.1.2.1) n)
    (hit : ∀ i, ∃ x, Rd_entry_d x (ρ.bound i).val j)
    (ex : ∃ y : {y // M.mem y Y}, Formula.satisfies (ρ.push y) φ) :
    ∃ y : {y // M.mem y Y}, (∃ x, Rd_entry_d x y.val j) ∧ Formula.satisfies (ρ.push y) φ := by
  classical
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let ξ : Env N n := ⟨fun i =>
    ⟨Classical.choose (hit i),f.inject.1.input_mem_of_pairMember
      (Classical.choose_spec (hit i))⟩,fun _ => Classical.choice N.nonempty⟩
  have eq i : Rd_entry_d (ξ.bound i).val (ρ.bound i).val j := Classical.choose_spec (hit i)
  have src := (f.source (.existsE φ) cp (.existsE hp) ξ ρ eq).mpr
    ((Formula.satisfies_exists_iff ..).mpr ex)
  obtain ⟨x,sat⟩ := (Formula.satisfies_exists_iff ..).mp src
  obtain_dep ⟨y,yy,xy⟩ := f.inject.1.2.2 x.val x.property
  exact ⟨⟨y,yy⟩,⟨x.val,xy⟩,(f.source φ cp hp (ξ.push x) (ρ.push ⟨y,yy⟩)
    (Fin.cases xy eq)).mp sat⟩

end YesMetaZFC.SetTheory.InnerModel
