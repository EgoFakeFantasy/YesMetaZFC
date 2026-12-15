import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSquare
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameProgram

/-! # 在原模型中物化任意带参二元询问 -/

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
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include Z

theoremₛ Dj_query_d.span_question_l (hw : M.IsOmega ω) (tr : M.TransitiveSet H)
    (sub : M.MemberSubset X H) {T : M.Domain → M.Domain → Prop}
    (ask : Dj_query_d N (n := 2) (fun x => T (x 0).val (x 1).val)) :
    ∃ U, Dj_on_d X U T := by
  obtain_dep ⟨a,i,s,_,run⟩ := ask.binary_code_l Z hw src tr
  obtainₛ U, _rel, read := ⟪x,y ∈ X | Ssk_wit_d(ω,c,H,y,a,i,s,x)⟫ using I
  refine ⟨U,fun x xx y yx => ?_⟩
  have r := run ⟨y,sub _ yx⟩ ⟨x,sub _ xx⟩
  exact (read x y).trans ⟨fun z => r.mp z.2.2,fun z => ⟨xx,yx,r.mpr z⟩⟩

end YesMetaZFC.SetTheory.InnerModel
