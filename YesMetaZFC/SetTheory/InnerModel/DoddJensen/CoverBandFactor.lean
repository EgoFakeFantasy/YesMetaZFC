import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandJoin
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandChange

/-! # 恒等索引和复合回读

应用在混合支撑上时，恒等索引属于内层；后面的交换律只要求两组三角形
在对象图的意义下成立，不假设外部坐标表属于代表的原层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Ja_value_d.band_ident_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : M.mem s X) :
    ∃ v, M.mem v X ∧ Fn0_d s s v ∧ ∀ i, M.mem i s → Rd_entry_d i i v := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq .newest (.bound 1)
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => s⟩
  have read y x : φ.denote ρ y x ↔ x = y := by
    simp only [schema_read,φ,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨v,vx,fv,sel⟩ := ja_uniform_l Z oa lx sx sx φ ρ (fun i => Fin.elim0 i)
    (fun i ii => ⟨i,ii,(read i i).mpr rfl⟩)
  refine ⟨v,vx,fv,fun i ii => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := fv.2.1 i ii
  exact ((read x i).mp (sel i x ix)).symm ▸ ix

omit Z in
theoremₛ Cp0_d.band_refine_l {e b v : M.Domain}
    (ce : Cp0_d κ s H e u f) (fb : Fn0_d κ t b) (fp : Fn0_d t s p)
    (ee : Cp0_d κ t s b p e) (fu : Fn0_d s H u) (gv : Cp0_d t s H p u v) :
    Cp0_d κ t H b v f := by
  refine ⟨ce.1,fun i ik => ?_⟩
  obtain_dep ⟨x,xt,ix⟩ := fb.2.1 i ik
  obtain_dep ⟨y,ys,xy⟩ := fp.2.1 x xt
  obtain_dep ⟨z,zh,yz⟩ := fu.2.1 y ys
  have iy := (ee.value_l fb fp ix).mpr xy
  exact ⟨x,xt,z,zh,ix,(gv.value_l fp fu xy).mpr yz,(ce.value_l ee.1 fu iy).mpr yz⟩

end YesMetaZFC.SetTheory.InnerModel
