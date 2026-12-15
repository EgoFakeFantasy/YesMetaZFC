import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandProject
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRows

/-! # 外壳内矩阵的有界解码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_frame_d.band_square_l (fr : Dj_frame_d k κ E δ F j) {J}
    (pe : M.mem p E) (qe : M.mem q E) (je : M.mem J E) :
    ∃ D, M.mem D E ∧ ∀ i, M.mem i κ → ∀ l, M.mem l κ →
      (Rd_entry_d i l D ↔ ∃ t, M.mem t J ∧ Rd_entry_d t i p ∧ Rd_entry_d t l q) := by
  have ke := fr.inject.1.input_mem_of_pairMember fr.move
  obtain_dep ⟨Q,qe',sq⟩ := fr.closed.exists_l k .prod ke ke ke
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (Formula.existsMem (.bound 4) (.conj (rd_entry0_m .newest (.bound 2) (.bound 6))
          (rd_entry0_m .newest (.bound 1) (.bound 7))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 4 := ⟨Fin.cases κ (Fin.cases J (Fin.cases p (fun _ => q))),fun _ => q⟩
  have sat z : φ.denote ρ z ↔ ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M z i l ∧
      ∃ t, M.mem t J ∧ Rd_entry_d t i p ∧ Rd_entry_d t l q := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,de,read⟩ := fr.sep qe' φ ρ (Fin.cases ke (Fin.cases je (Fin.cases pe (fun _ => qe))))
  refine ⟨D,de,fun i ik l lk => ⟨?_,?_⟩⟩
  · rintro ⟨z,il,zd⟩
    obtain_dep ⟨a,_,b,_,ab,rest⟩ := (sat z).mp ((read z).mp zd).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M il ab
    exact rest
  · intro h
    obtain ⟨z,il⟩ := (kp_pair_l k).total i l
    exact ⟨z,il,(read z).mpr ⟨(sq z).mpr ⟨i,l,ik,lk,il⟩,(sat z).mpr ⟨i,ik,l,lk,il,h⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
