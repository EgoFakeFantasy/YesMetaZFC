import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrbit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHull

/-! # 主码映射沿原基换谓词

谓词 U、V 仅给出图在两个扩充域上的有界初等性。
基关系 B、A 由同一张图传送，因而其所有实际截面也同图传送。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Spred_s0map_d.window_rebase_l {l N e W}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s0map_d I c R d S j sx.1 sy.1)
    (lx : Ra_level_d B X) (ty : M.TransitiveSet Y) (th : M.TransitiveSet H)
    (yh : M.MemberSubset Y H)
    (ba : Rd_entry_d B A j) (bx : Spred_d I l X B N) (ah : Spred_d I e H A W) :
    Spred_s0map_d I l N e W j bx.1 ah.1 := by
  obtain_dep ⟨a,oa,low⟩ := lx
  have tx := ja_value_trans_l K low
  have old := h.fin_map_l k sx sy tx ty
  have big : M.IsSetInjectionFromTo I j X H :=
    ⟨fn0_function_l k ((fn0_of_function_l k old.inject.1).mono_target_l yh),old.inject.2⟩
  have fin : Ra_fin_map_d k X B H A j := by
    refine ⟨big,old.member,old.transitive,?_,old.rud⟩
    intro b d v w bv dw cut
    let ρ (u b d : M.Domain) : Env M 3 := ⟨Fin.cases u (Fin.cases b (fun _ => d)),fun _ => u⟩
    let φ : Formula 1 3 := ra_cut_m (.bound 0) (.bound 1) (.bound 2)
    have read u b d : Formula.satisfies (ρ u b d) φ ↔ Ra_cut_d u b d := ra_cut_sat_l ..
    have eq := h.base_l I k sx sy tx ty (p := φ) (ra_cut_delta_l ..)
      (ra_cut_m_freeClosed _ _ _ rfl rfl rfl) (ρ B b d) (ρ A v w)
      (Fin.cases ba (Fin.cases bv (fun _ => dw)))
    exact (read A v w).mp (eq.mp ((read B b d).mpr cut))
  exact fin.s0_l Z ⟨a,oa,low⟩ th bx ah

end YesMetaZFC.SetTheory.InnerModel
