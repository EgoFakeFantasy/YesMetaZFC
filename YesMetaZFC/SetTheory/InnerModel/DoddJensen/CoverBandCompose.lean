import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandBall

/-! # 内窗选逆表，再在外壳作有界复合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ja_value_d.band_inner_l (oe : M.IsOrdinal η) (lx : Ja_value_d A η X)
    (ke : M.mem κ X) (tx : M.mem T X) (ne : ∃ x, M.mem x T) (fe : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f T κ) :
    ∃ g, M.mem g X ∧ Fn0_d κ T g ∧ ∀ x, M.mem x T → ∃ i, M.mem i κ ∧ Rd_entry_d i x g := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 1) (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => f⟩
  have read v i : φ.denote ρ v i ↔ ∀ w, M.mem w T → Rd_entry_d w i f → w = v := by
    simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g,ge,fn,sel⟩ := ja_uniform_l Z oe lx ke tx φ ρ (Fin.cases tx (fun _ => fe)) (by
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

theoremₛ Dj_frame_d.band_compose_l (fr : Dj_frame_d k κ E δ F j)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (xe : M.MemberSubset X E)
    (se : M.mem s E) (tx : M.mem t X) (pe : M.mem p E) (qe : M.mem q E)
    (fp : Fn0_d κ s p) (fq : Fn0_d s t q) :
    ∃ r, M.mem r E ∧ Cp0_d κ s t p q r := by
  have kx := fr.inject.1.input_mem_of_pairMember fr.move
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (rd_entry0_m .newest (.bound 2) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases s (Fin.cases p (fun _ => q)), fun _ => κ⟩
  have read i w : φ.denote ρ w i ↔ ∃ v, M.mem v s ∧ Rd_entry_d i v p ∧ Rd_entry_d v w q := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨r, rx, fr, sel⟩ := fr.band_select_l Z oa lx xe kx tx φ ρ
    (Fin.cases se (Fin.cases pe (fun _ => qe))) (by
      intro i hi
      obtain_dep ⟨v, vk, iv⟩ := fp.2.1 i hi
      obtain_dep ⟨w, wk, vw⟩ := fq.2.1 v vk
      exact ⟨w, wk, (read i w).mpr ⟨v, vk, iv, vw⟩⟩)
  have cr : Cp0_d κ s t p q r := by
    refine ⟨fr, fun i hi => ?_⟩
    obtain_dep ⟨w, wk, iw⟩ := fr.2.1 i hi
    obtain_dep ⟨v, vk, iv, vw⟩ := (read i w).mp (sel i w iw)
    exact ⟨v, vk, w, wk, iv, vw, iw⟩
  exact ⟨r,rx,cr⟩
end YesMetaZFC.SetTheory.InnerModel
