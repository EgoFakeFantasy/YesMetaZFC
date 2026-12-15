import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalWitness
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerOperation

/-! # 小关系窗在有界映射下的表传递 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Dj_embedding_d.span_bounded_l (hw : M.IsOmega ω)
    (h : Dj_embedding_d k ω X Y q) : Dj_bounded_map_d X Y q := by
  obtain_dep ⟨tx,ty,c,R,d,S,src,dst,map⟩ := h
  refine ⟨tx,ty,fn0_of_function_l k map.1.1,?_⟩
  intro n φ dp cp
  exact smap_delta_l I Z hw tx ty src dst map φ cp dp

theoremₛ Dj_bounded_map_d.span_change_l (h : Dj_bounded_map_d X Y q)
    {n} (φ : Delta0BinarySchema n) {ρ σ : Env M n}
    (cor : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) q)
    (ab : Rd_entry_d A B q) (uv : Rd_entry_d U V q)
    (law : Dj_on_d A U (φ.denote ρ)) : Dj_on_d B V (φ.denote σ) := by
  let e (i : Fin n) : Term (n+4) := .bound i.succ.succ.succ.succ
  let ψ : Formula 1 (n+2) := Formula.forallMem (.bound 1) (Formula.forallMem (.bound 2)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 2))
      (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))
  have abs := h.delta (φ := ψ) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (φ.delta0.bind_l _)))) (by
      simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed,e])
    ((ρ.push A).push U) ((σ.push B).push V) (Fin.cases uv (Fin.cases ab cor))
  have read (ν : Env M n) a u :
      Formula.satisfies ((ν.push a).push u) ψ ↔ Dj_on_d a u (φ.denote ν) := by
    simp only [ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      rd_entry0_sat_l Z.1,binary_pred_sat_l]
    rfl
  exact (read σ B V).mp (abs.mp ((read ρ A U).mpr law))

end YesMetaZFC.SetTheory.InnerModel
