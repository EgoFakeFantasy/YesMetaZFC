import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanRenew

/-! # 任一可达解释具有真正的符号扩张 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lh : Ja_value_d A a H)
  (sys : Dj_flame_system_d k ω H η Γ)

include hw oa lh sys in
theoremₛ Dj_flame_system_d.witness_l (dc : M.mem d Γ) :
    ∃ e, M.mem e Γ ∧ Dj_pair_preserve_d k ω H d e ∧
      ∀ T U, Dj_coal_d k ω H d T →
        (∀ x, M.mem x H → ∀ y, M.mem y H → (Rd_entry_d x y U ↔ ¬ Rd_entry_d x y T)) →
          Dj_coal_d k ω H e U := by
  obtain ⟨_,_,high,amen,_,e,eg,_,_,_,_,low,g,native⟩ := sys _ dc
  have tr := ja_value_trans_l K lh
  refine ⟨e,eg,fun T at₀ => ?_,?_⟩
  · exact Dj_query_d.coal_l Z low hw tr
      (Dj_names_d.flame_l Z high g native (at₀.query_l Z high hw oa lh amen) true)
  intro T U at₀ test
  have b := Dj_names_d.flame_l Z high g native (at₀.query_l Z high hw oa lh amen) false
  exact Dj_query_d.coal_l Z low hw tr
    (b.iff_l fun x => (test _ (x 0).property _ (x 1).property).symm)

theoremₛ Dj_coal_d.flame_l (r : Dj_coal_d k ω H c R) :
    Dj_flame_d k ω H Γ c R :=
  fun d dg move => ⟨d,dg,fun _ h => h,move R r⟩

end YesMetaZFC.SetTheory.InnerModel
