import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalPacked

/-! # 小窗的有界图传递每一个真方块 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_bounded_map_d.span_cartesian_l (r : Dj_bounded_map_d L A j)
    (closed : Rd_closed_d L)
    {s s'} (ss : Rd_entry_d s s' j) :
    ∃ t t', M.mem t L ∧ Rd_entry_d t t' j ∧ M.IsCartesianProduct I t s s ∧ M.IsCartesianProduct I t' s' s' := by
  have sl := (r.graph.bound_l ss).1
  obtain_dep ⟨t,tl,p⟩ := closed.exists_l k .prod sl sl sl
  obtain_dep ⟨u,_,tu⟩ := r.graph.2.1 t tl
  let q := rd_graph_m .prod (.newest : Term 2) .newest .newest (.bound 1)
  let ρ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have law x y : Formula.satisfies (ρ x y) q ↔ Rd_fun_d .prod x x x y := rd_graph_sat_l k ..
  have test := r.delta (φ := q) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ s t) (ρ s' u) (Fin.cases ss (fun _ => tu))
  have lift {x y} (h : Rd_fun_d .prod x x x y) : M.IsCartesianProduct I y x x :=
    fun w => (h w).trans ⟨fun ⟨a,b,ha,hb,tag⟩ => ⟨a,ha,b,hb,tag⟩,
      fun ⟨a,ha,b,hb,tag⟩ => ⟨a,b,ha,hb,tag⟩⟩
  exact ⟨t,u,tl,tu,lift p,lift ((law s' u).mp (test.mp ((law s t).mpr p)))⟩


end YesMetaZFC.SetTheory.InnerModel
