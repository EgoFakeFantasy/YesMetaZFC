import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanCurrent

/-! # 终端询问回升到原首缺口层，不预设终端等于顶层 -/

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


theoremₛ dj_span_up_l {G : M.Domain → Prop} (alg : Rj_algebra_d κ X G)
    (tr : M.TransitiveSet H) (sub : M.MemberSubset X H)
    (te : M.TransitiveSet E) (xe : M.MemberSubset X E)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (tower : H = E ∨ ∃ b U e D g, ∃ top : Spred_d I b E U e,
      Dj_names_d k ω src top D g ∧
      Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val g)) :
    Rj_coded_d X G E := by
  rcases tower with rfl | ⟨b,U,e,D',g,top,names,native⟩
  · exact dj_span_read_l Z src alg tr sub board cell all
  · exact dj_span_chart_l Z src alg tr board cell all top names te xe native

end YesMetaZFC.SetTheory.InnerModel
