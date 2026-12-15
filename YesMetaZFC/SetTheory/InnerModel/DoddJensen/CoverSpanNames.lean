import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanCells

/-! # 任一顺从扩充上一阶归约的有限低名 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z

theoremₛ Ra_r1_d.span_cells_l {c' S' : M.Domain} (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (gap : Ra_first_gap_d R η X a H T) (amen : Ra_closed_d P H)
    (red : Ra_r1_d k ω R a c H η p β B Q c' S') (ph : M.mem p H)
    (names : Ra_r1_gen_d k ω c H η p) :
    ∃ D, Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y := by
  have be : M.MemberSubset β η := fun x xb =>
    (red.height x).mpr ⟨ja_value_ordinals_l K red.index.1 red.level x xb,red.index.1.mem xb⟩
  obtain ⟨φ,ds,cs,read⟩ := red.window_names_l Z hw gap.ordinal gap.level src amen le names
  refine Spred_d.span_cells_l Z src hw (ja_value_trans_l K gap.level)
    (ja_value_mono_l K gap.above lx gap.level) ph ds cs ?_
  intro y yh
  obtain_dep ⟨t,tb,_,_,lookup⟩ := read y yh
  exact ⟨t,ja_value_mono_l K be red.level lx t tb,lookup⟩

end YesMetaZFC.SetTheory.InnerModel
