import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandPick

/-! # 只在外部 E 里重排混合列 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G : M.Domain}

theoremₛ Dj_frame_d.band_outer_l (s : Dj_frame_d k κ E δ F j)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (xe : M.MemberSubset X E)
    (tx : M.mem t X) (pe : M.mem p E) (qe : M.mem q E)
    (fp : Fn0_d κ κ p) (fq : Fn0_d κ t q) :
    ∃ r, M.mem r E ∧ Cp0_d κ κ t p q r := by
  have kx := s.inject.1.input_mem_of_pairMember s.move
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (rd_entry0_m .newest (.bound 2) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases p (fun _ => q)), fun _ => κ⟩
  have read i w : φ.denote ρ w i ↔ ∃ v, M.mem v κ ∧ Rd_entry_d i v p ∧ Rd_entry_d v w q := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨r, rx, fr, sel⟩ := s.band_select_l Z oa lx xe kx tx φ ρ
    (Fin.cases kx (Fin.cases pe (fun _ => qe))) (by
      intro i hi
      obtain_dep ⟨v, vk, iv⟩ := fp.2.1 i hi
      obtain_dep ⟨w, wk, vw⟩ := fq.2.1 v vk
      exact ⟨w, wk, (read i w).mpr ⟨v, vk, iv, vw⟩⟩)
  have cr : Cp0_d κ κ t p q r := by
    refine ⟨fr, fun i hi => ?_⟩
    obtain_dep ⟨w, wk, iw⟩ := fr.2.1 i hi
    obtain_dep ⟨v, vk, iv, vw⟩ := (read i w).mp (sel i w iw)
    exact ⟨v, vk, w, wk, iv, vw, iw⟩
  exact ⟨r,rx,cr⟩

theoremₛ Dj_band_pool_d.band_project_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (fr : Dj_frame_d k κ E δ F j) (oe : M.IsOrdinal η)
    (lx : Ja_value_d A η X) (xe : M.MemberSubset X E) : Dj_projectable_d κ E H G := by
  intro p f pe fp fg
  obtain_dep ⟨ff,s,se,e,ee,u,fe,fu,rep,cf⟩ := (pool f).mp fg
  obtain_dep ⟨b,be,cb⟩ := fr.band_outer_l Z oe lx xe (ja_value_ordinals_l K oe lx s se) pe ee fp fe
  obtain_dep ⟨v,cv⟩ := cp0_exists_l k fp ff
  have live := Cp0_d.assoc_l fe fp cb fu cf cv
  exact ⟨v,(pool v).mpr ⟨cv.1,s,se,b,be,u,cb.1,fu,rep,live⟩,cv⟩

end YesMetaZFC.SetTheory.InnerModel
