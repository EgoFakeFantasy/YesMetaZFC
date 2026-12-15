import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanPositive

/-! # 两个延迟图的公共读取与存在合成 -/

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

theoremₛ Dj_flame_system_d.combine_l (rp : Dj_flame_d k ω H Γ c R)
    (sp : Dj_flame_d k ω H Γ c S) {T : M.Domain → M.Domain → Prop}
    (mk : ∀ {P V d} (src : Spred_d I d H P V),
      let N := smdl_structure_l I (R := V) src.1.2.1
      Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val R) →
      Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val S) →
      Dj_query_d N (n := 2) (fun x => T (x 0).val (x 1).val)) :
    Rj_rel_d H (Dj_flame_d k ω H Γ c) T := by
  apply dj_flame_positive_l Z hw lh cg
  intro d dg cd
  obtain_dep ⟨e,eg,de,re⟩ := rp d dg cd
  obtain_dep ⟨f,fg,ef,sf⟩ := sp e eg (fun T h => de T (cd T h))
  obtain ⟨_,_,src,amen,_⟩ := sys f fg
  refine ⟨f,fg,fun T h => ef T (de T h),_,_,src,?_⟩
  exact mk src ((ef R re).query_l Z src hw oa lh amen) (sf.query_l Z src hw oa lh amen)

theoremₛ Dj_flame_system_d.comp_l (rp : Dj_flame_d k ω H Γ c R)
    (sp : Dj_flame_d k ω H Γ c S) :
    Rj_rel_d H (Dj_flame_d k ω H Γ c)
      (fun x y => ∃ z, M.mem z H ∧ Rd_entry_d x z R ∧ Rd_entry_d z y S) := by
  apply sys.combine_l Z hw oa lh cg rp sp
  intro P V d src
  dsimp only
  intro r s
  let left : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
  let right : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
  apply ((r.rename_l left).conj_l (s.rename_l right)).exists_l.iff_l
  intro x
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,h⟩,fun ⟨z,zh,h⟩ => ⟨⟨z,zh⟩,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
