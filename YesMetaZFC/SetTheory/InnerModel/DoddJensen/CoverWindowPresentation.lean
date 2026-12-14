import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowAdmissible
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCollapse

/-! # 整个正则基数上的编码关系恢复 H(τ)

编号整个传递容器，不要求存在更短的编号。对每个遗传小集 x，单独
截断至覆盖 x 的传递闭包的一个窗口，重新坍塌这个窗口而得到同一个 x。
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

theoremₛ dj_window_presentation_l (reg : M.IsRegularCardinal I τ) (wt : M.mem ω τ)
    (rel : M.IsSetRelationOn I R τ) (lx : Ja_value_d R τ X)
    (code : Wc_map_d τ R Y f) (inj : M.IsSetInjectionFromTo I f τ Y)
    (hh : H_d I τ F) (inc : M.MemberSubset F Y) : X = F := by
  have lim := reg.isLimitOrdinal
  apply Z.1.eq_of_same_members
  intro x
  refine ⟨dj_window_part_l C hw lim wt hh rel lx x,fun xf => ?_⟩
  have hx := (hh x).mp xf
  obtain_dep ⟨U,μ,tc,mt,sm⟩ := hx
  obtain_dep ⟨i,_,edge⟩ := code.onto x (inc x xf)
  obtainₛ D,pre := ⟪a ∈ τ | ∃ y ∈ U, rd_entry0_sat_l(a,y,f)⟫ via₀ k
  have dt : M.MemberSubset D τ := fun a ad => ((pre a).mp ad).1
  obtainₛ g,res := ⟪f ↾ D⟫ using I
  have fun' := res.isSetFunctionFromTo inj.1 dt
  have into : M.IsSetInjectionFromTo I g D U := by
    refine ⟨⟨fun'.1,fun'.2.1,?_⟩,fun a b z az bz =>
      inj.2 a b z ((res.2 a z).mp az).2 ((res.2 b z).mp bz).2⟩
    intro a ad
    obtain_dep ⟨_,y,yu,ay⟩ := (pre a).mp ad
    exact ⟨y,yu,(res.2 a y).mpr ⟨ad,ay⟩⟩
  obtain_dep ⟨_,number⟩ := sm
  have hi := Fc_high_d.of_bound_l I lim (μ := μ)
    (fun _ sub => ZF.small_subset_bounded_l I Z reg sub mt)
  obtain_dep ⟨a,at',da⟩ := hi D dt (ZF.exists_compositionInjection Z I into number)
  have ax := ja_value_ordinals_l K lim.1 lx a at'
  have cl := ja_value_closed_l K lim.1 lx
  obtain_dep ⟨P,px,sq⟩ := ja_prod_l k cl.1 ax ax
  obtain_dep ⟨S,cut⟩ := ra_cut_exists_l k R P
  have sr : M.IsSetRelationOn I S a := by
    constructor
    · intro p ps
      obtain_dep ⟨u,_,v,_,uv⟩ := (sq p).mp (cut.1 p ps).1
      exact ⟨u,v,uv⟩
    · rintro u v ⟨p,tag,ps⟩
      obtain_dep ⟨w,wa,z,za,pair⟩ := (sq p).mp (cut.1 p ps).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
      exact ⟨wa,za⟩
  have read u v (ua : M.mem u a) (va : M.mem v a) :
      Rd_entry_d u v S ↔ Rd_entry_d u v R := by
    constructor
    · rintro ⟨p,pair,ps⟩
      exact ⟨p,pair,(cut.1 p ps).2⟩
    · rintro ⟨p,pair,pr⟩
      exact ⟨p,pair,cut.2 p ((sq p).mpr ⟨u,ua,v,va,pair⟩) pr⟩
  have build := dj_window_local_build_l Z code edge tc.1 tc.2.1 (lim.1.mem at')
    (lim.1.transitive a at') (fun b y by' yu =>
      da b ((pre b).mpr ⟨(code.function.bound_l by').1,y,yu,by'⟩)) sr read
  exact dj_window_absorb_l C hw reg wt rel lx (cl.2 P px S cut) ((hh x).mp xf) build

end YesMetaZFC.SetTheory.InnerModel
