import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowChallenge

/-! # 表值属于壳的像，小表值逐点也在像内

参数在最后选取，函数图和目标集却预先固定；因此只需反射
有界的图求值公式。小表值的逐点提升调用原壳的 capture。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


theoremₛ Dj_hull_map_d.window_response_l (h : Dj_hull_map_d k ω μ δ κ B j Φ)
    (fn : M.IsSetFunctionFromTo I f D T) (pd : M.mem p D)
    (table : ∃ g, Rd_entry_d g f j) (bound : ∃ U, Rd_entry_d U T j)
    (hit : ∃ a, Rd_entry_d a p j) :
    ∃ Y, Rd_entry_d p Y f ∧ M.mem Y T ∧
      (M.CardinalLessOrEqual I Y μ → ∀ y, M.mem y Y → ∃ x, Rd_entry_d x y j) := by
  obtain_dep ⟨g,gf⟩ := table
  obtain_dep ⟨U,ut⟩ := bound
  obtain_dep ⟨a,ap⟩ := hit
  let m := h.toLr_map_d
  let ψ := Formula.existsMem (.bound 2 : Term 3) (rd_entry0_m (.bound 1) .newest (.bound 2))
  let ρ (x q R : M.Domain) : Env M 3 := ⟨fun i => [x,q,R].get i,fun _ => x⟩
  have read x q R : Formula.satisfies (ρ x q R) ψ ↔
      ∃ y, M.mem y R ∧ Rd_entry_d x y q := by
    simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have eq := m.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ])
    (.existsMem _ (rd_entry0_delta_l ..)) (ρ a g U) (ρ p f T)
    (Fin.cases ap (Fin.cases gf (Fin.cases ut (fun i => i.elim0))))
  obtain_dep ⟨X,xu,ax⟩ := (read a g U).mp (eq.mpr ((read p f T).mpr (fn.2.2 p pd)))
  obtain_dep ⟨Y,xy⟩ := m.value_l (h.trans U (m.src_l ut) X xu)
  refine ⟨Y,(m.entry_l Z hw ap xy gf).mp ax,(m.mem_l Z hw xy ut).mp xu,?_⟩
  intro small y yy
  exact (h.capture xy small y yy).imp fun _ z => z.2

end YesMetaZFC.SetTheory.InnerModel
