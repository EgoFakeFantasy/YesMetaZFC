import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandCore

/-! # 外坐标表枚举及保持满性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_frame_d.band_surject_l (fr : Dj_frame_d k κ E δ F j)
    (oe : M.IsOrdinal η) (lx : Ja_value_d A η X) (xe : M.MemberSubset X E)
    (ke : M.mem κ E) (tx : M.mem T X) (ne : ∃ x, M.mem x T) (fe : M.mem f E)
    (inj : M.IsSetInjectionFromTo I f T κ) :
    ∃ g, M.mem g E ∧ Fn0_d κ T g ∧ ∀ x, M.mem x T → ∃ i, M.mem i κ ∧ Rd_entry_d i x g := by
  have te := xe T tx
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 1) (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => f⟩
  have read v i : φ.denote ρ v i ↔ ∀ w, M.mem w T → Rd_entry_d w i f → w = v := by
    simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g,ge,fn,sel⟩ := fr.band_select_l Z oe lx xe ke tx φ ρ (Fin.cases te (fun _ => fe)) (by
    intro i _
    by_cases hit : ∃ x, M.mem x T ∧ Rd_entry_d x i f
    · obtain_dep ⟨x,xt,xi⟩ := hit
      exact ⟨x,xt,(read x i).mpr fun w _ wi => inj.2 w x i wi xi⟩
    obtain_dep ⟨v,vt⟩ := ne
    exact ⟨v,vt,(read v i).mpr fun w wt wi => (hit ⟨w,wt,wi⟩).elim⟩)
  refine ⟨g,ge,fn,?_⟩
  intro x xt
  obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x xt
  obtain_dep ⟨v,_,iv⟩ := fn.2.1 i ik
  exact ⟨i,ik,((read v i).mp (sel i v iv) x xt xi).symm ▸ iv⟩

theoremₛ Dj_frame_d.band_maps_l (fr : Dj_frame_d k κ E δ F j)
    (ab : Rd_entry_d a A j) (fg : Rd_entry_d f g j)
    (fn : Fn0_d κ a f) (onto : ∀ x, M.mem x a → ∃ i, M.mem i κ ∧ Rd_entry_d i x f) :
    Fn0_d δ A g ∧ ∀ y, M.mem y A → ∃ ξ, M.mem ξ δ ∧ Rd_entry_d ξ y g := by
  let φ : Formula 1 3 := .conj (fn0_m .newest (.bound 1) (.bound 2))
    (Formula.forallMem (.bound 1) (Formula.existsMem (.bound 1)
      (rd_entry0_m .newest (.bound 1) (.bound 4))))
  let ρ (u v w : M.Domain) : Env M 3 := ⟨Fin.cases u (Fin.cases v (fun _ => w)),fun _ => u⟩
  have read u v w : Formula.satisfies (ρ u v w) φ ↔
      Fn0_d u v w ∧ ∀ x, M.mem x v → ∃ i, M.mem i u ∧ Rd_entry_d i x w := by
    simp only [φ,Formula.satisfies_conj_iff,fn0_sat_l Z.1,Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have abs := fr.delta (p := φ) (.conj (fn0_delta_l ..) (.forallMem _
    (.existsMem _ (rd_entry0_delta_l ..)))) (by
      exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,
        by simp -implicitDefEqProofs⟩)
    (ρ κ a f) (ρ δ A g) (Fin.cases fr.move (Fin.cases ab (fun _ => fg)))
  exact (read δ A g).mp (abs.mp ((read κ a f).mpr ⟨fn,onto⟩))

end YesMetaZFC.SetTheory.InnerModel
