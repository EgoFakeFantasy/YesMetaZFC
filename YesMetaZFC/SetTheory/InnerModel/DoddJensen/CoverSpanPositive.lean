import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanProgramBoard

/-! # 每次可继续正读同一关系即得一个内部的持续关系图 -/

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
  (sys : Dj_flame_system_d k ω H η Γ) (cg : M.mem c Γ)
include hw oa lh sys cg

omit sys oa in
theoremₛ dj_flame_positive_l {T : M.Domain → M.Domain → Prop}
    (go : ∀ d, M.mem d Γ → Dj_pair_preserve_d k ω H c d →
      ∃ e, M.mem e Γ ∧ Dj_pair_preserve_d k ω H d e ∧
        ∃ P V, ∃ src : Spred_d I e H P V,
          Dj_query_d (smdl_structure_l I (R := V) src.1.2.1) (n := 2)
            (fun x => T (x 0).val (x 1).val)) :
    Rj_rel_d H (Dj_flame_d k ω H Γ c) T := by
  obtain ⟨_,_,_,_,_,s,r⟩ := go c cg (fun _ t => t)
  obtain_dep ⟨U,_,read⟩ := Dj_query_d.program_board_l Z s hw (ja_value_trans_l K lh) (T := T) r
  refine ⟨U,?_,read⟩
  intro d dg cd
  obtain ⟨e,eg,de,P,V,src,query⟩ := go d dg cd
  refine ⟨e,eg,de,Dj_query_d.coal_l Z src hw (ja_value_trans_l K lh) ?_⟩
  exact query.iff_l (fun x => (read _ (x 0).property _ (x 1).property).symm)

theoremₛ Dj_flame_system_d.negative_l (rp : Dj_flame_d k ω H Γ c R) :
    Rj_rel_d H (Dj_flame_d k ω H Γ c) (fun x y => ¬ Rd_entry_d x y R) := by
  apply dj_flame_positive_l Z hw lh cg
  intro d dg cd
  obtain_dep ⟨e,eg,de,re⟩ := rp d dg cd
  obtain ⟨_,_,high,amen,_,f,fg,_,_,_,_,low,g,native⟩ := sys e eg
  have move := fun T (h : Dj_coal_d k ω H e T) =>
    Dj_query_d.coal_l Z low hw (ja_value_trans_l K lh) (R := T)
      (Dj_names_d.flame_l Z high g native (h.query_l Z high hw oa lh amen) true)
  exact ⟨f,fg,fun T r => move T (de T r),_,_,low,Dj_names_d.flame_l Z high g native
    (re.query_l Z high hw oa lh amen) false⟩

end YesMetaZFC.SetTheory.InnerModel
