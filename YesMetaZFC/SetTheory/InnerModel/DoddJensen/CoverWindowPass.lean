import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowQuery

/-! # 取标记在先，决定低壳在后 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_pass_l
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S)
    {n} {P : (Fin (n+1) → {y // M.mem y Y}) → Prop}
    (h : Dj_query_d (smdl_structure_l I (R := S) sy.1.2.1) P) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 sy.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      ∀ v : Fin n → {y // M.mem y Y}, (∀ i, ∃ x, Rd_entry_d x (v i).val j) →
      (∃ y, P (Fin.cases y v)) →
      ∃ y : {y // M.mem y Y}, (∃ x, Rd_entry_d x y.val j) ∧ P (Fin.cases y v) := by
  classical
  let N := smdl_structure_l I (R := S) sy.1.2.1
  obtain ⟨a,φ,w,hp,cp,read⟩ := h.window_expose_l
  let u : Fin a → N.Domain :=
    fun i => Sum.elim (fun _ => Classical.choice N.nonempty) id (w i)
  obtain_dep ⟨p,py,mark⟩ := dj_window_mark_l Z oa ly sy.1.2.1 u
  refine ⟨p,py,?_⟩
  intro c' X' U' R' j' sx f tx pr v hit ex
  let ρ : Env N a := ⟨fun i => Sum.elim v id (w i),fun _ => Classical.choice N.nonempty⟩
  have inside i : ∃ x, Rd_entry_d x (ρ.bound i).val j' := by
    have h' := mark (fun y => ∃ x, Rd_entry_d x y j') pr
      (fun {x y z} => f.window_split_l Z sx sy tx (ja_value_trans_l K ly)) i
    change ∃ x, Rd_entry_d x (Sum.elim v id (w i)).val j'
    dsimp only [u] at h'
    cases he : w i with
    | inl r => exact hit r
    | inr r => rw [he] at h'; exact h'
  obtain ⟨y,xy,out⟩ := f.window_exists_l Z sx sy hp cp ρ inside
    (ex.imp fun z hz => (read v z).mpr hz)
  exact ⟨y,xy,(read v y).mp out⟩

end YesMetaZFC.SetTheory.InnerModel
