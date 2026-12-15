import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandSeparate

/-! # 读名图上的真二元矩阵和同一扩张子 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable {P G : M.Domain}
variable {src : Spred_d I c H P R}

theoremₛ Dj_table_trace_d.band_ext_l (fn : ∀ g, M.mem g G → Fn0_d κ H g)
    (fr : Dj_frame_d k κ E δ F j) (tr : M.TransitiveSet H)
    (project : Dj_projectable_d κ E H G) (test : Dj_table_trace_d k src κ E G)
    (pe : M.mem p E) (qe : M.mem q E) (fp : Fn0_d κ κ p) (fq : Fn0_d κ κ q)
    (onto : ∀ i, M.mem i κ → ∀ l, M.mem l κ →
      ∃ t, M.mem t κ ∧ Rd_entry_d t i p ∧ Rd_entry_d t l q)
    (kd : M.mem κ δ) : Dj_ext_d k κ E δ δ F j H G := by
  have joint : Dj_directed_d κ δ j := fun _ _ => fr.combine_l Z pe qe fp fq onto
  refine ⟨fr,fun _ h => h,⟨κ,kd⟩,joint,fn,?_,?_⟩
  · intro f g fg gg
    let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
    exact Dj_table_trace_d.band_cross_l Z (src := src) fn fr tr project test pe qe fp fq onto fg gg
      (φ := φ) (.atom ..) ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
      (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  · intro f g fg gg
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    exact Dj_table_trace_d.band_cross_l Z (src := src) fn fr tr project test pe qe fp fq onto fg gg
      (φ := φ) (.mem ..) ⟨rfl,rfl⟩ (fun _ => Formula.satisfies_mem_iff ..)

end YesMetaZFC.SetTheory.InnerModel
