import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowHere

/-! # 用同一个内部像集记录低壳与父层命名图的合成。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P G l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
  {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "Low" => {z // M.mem z Y}
local_alias "High" => {z // M.mem z H}

include r


theoremₛ Dj_names_d.window_join_l (j : M.Domain) :
    ∃ W, M.MemberSubset W H ∧
      ∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G := by
  obtainₛ W, read := ⟪z ∈ H | ∃ a, (∃ b, rd_entry0_sat_l(b,a,j)) ∧ rd_entry0_sat_l(a,z,G)⟫
  refine ⟨W,fun z hz => ((read z).mp hz).1,fun z => ?_⟩
  refine ⟨fun hz => ((read z).mp hz).2,?_⟩
  rintro ⟨a,ar,az⟩
  exact (read z).mpr ⟨(r.fn.bound_l az).2,a,ar,az⟩

end YesMetaZFC.SetTheory.InnerModel
