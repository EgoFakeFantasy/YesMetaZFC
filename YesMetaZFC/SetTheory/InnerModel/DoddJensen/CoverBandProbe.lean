import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandReal

/-! # 用低表的两列矩阵读取关系，不假定代表在内层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_frame_d.band_probe_l (fr : Dj_frame_d k κ E δ F j)
    (ab : Rd_entry_d a A j) (fg : Rd_entry_d f g j)
    (ff : Fn0_d κ a f) (ft : Fn0_d δ A g) {P : M.Domain → M.Domain → Prop}
    (mat : Dj_matrix_in_d κ E (Dj_apply_d f f P))
    {p : Formula 1 8} (d : p.IsDelta0) (cp : p.FreeClosed)
    (law : ∀ ρ : Env M 8, Formula.satisfies ρ p ↔ P (ρ.bound 1) (ρ.bound 0))
    {ξ ζ x y} (ix : Rd_entry_d ξ x g) (ly : Rd_entry_d ζ y g) :
    Dj_two_d κ j ξ ζ (Dj_apply_d f f P) ↔ P x y := by
  obtain_dep ⟨D,de,graph⟩ := mat
  obtain_dep ⟨J,_,dj⟩ := fr.inject.1.2.2 D de
  let φ : Formula 1 4 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (Formula.forallMem (.bound 3) (Formula.forallMem (.bound 4)
      (.imp (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))
        (.imp (rd_entry0_m (.bound 2) .newest (.bound 6))
          (.iff (rd_entry0_m (.bound 3) (.bound 2) (.bound 7)) p))))))
  let ρ (r t e b : M.Domain) : Env M 4 :=
    ⟨Fin.cases r (Fin.cases t (Fin.cases e (fun _ => b))),fun _ => r⟩
  have read r t e b : Formula.satisfies (ρ r t e b) φ ↔
      ∀ i, M.mem i r → ∀ l, M.mem l r → ∀ u, M.mem u t → ∀ v, M.mem v t →
      Rd_entry_d i u e → Rd_entry_d l v e → (Rd_entry_d i l b ↔ P u v) := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1,law]
    rfl
  have abs := fr.delta (p := φ) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.iff (rd_entry0_delta_l ..) d))))))) (by
        simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed,cp])
    (ρ κ a f D) (ρ δ A g J) (Fin.cases fr.move (Fin.cases ab (Fin.cases fg (fun _ => dj))))
  have hit := (read δ A g J).mp (abs.mp ((read κ a f D).mpr (fun i ik l lk u _ v _ iu lv =>
    (graph i ik l lk).trans (dj_apply_iff_l ff ff iu lv P))))
  exact (fr.read_l Z (ft.bound_l ix).1 (ft.bound_l ly).1 dj graph).trans
    (hit _ (ft.bound_l ix).1 _ (ft.bound_l ly).1 _ (ft.bound_l ix).2 _ (ft.bound_l ly).2 ix ly)

end YesMetaZFC.SetTheory.InnerModel
