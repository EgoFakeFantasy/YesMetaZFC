import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanEnd
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSeed

/-! # 一个已编号的低域及其逐点像的真实 K 小包络 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw


theoremₛ Dj_bounded_map_d.span_pocket_l
    (m : Dj_bounded_map_d H L j) (cl : Dj_core_d k ω L)
    (small : Dj_hit_d k ω μ j σ)
    (bh : M.mem B H) (sh : M.mem σ H) (fh : M.mem f H)
    (inj : M.IsSetInjectionFromTo I f B σ) : Dj_hit_d k ω μ j B := by
  obtain_dep ⟨D,prod⟩ := KP.kprod_exists_l k L L
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (kpair0_m (.bound 1) .newest .newest)
    delta0 := deltaₛ .existsMem _ (kpair0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  obtain_dep ⟨P,cp,cut⟩ := (cl.product_l Z hw cl prod).sep_l Z hw φ ρ (fun _ => cl)
  have read p : M.mem p P ↔ M.mem p D ∧ ∃ y, M.mem y L ∧ KPair_d M p y y := by
    simp only [cut,φ,schema_read,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  apply m.span_hit_l C hw cl small bh sh fh inj cp
  intro x xb y xy
  have yl := (m.graph.bound_l xy).2
  obtain ⟨p,tag⟩ := I.total y y
  refine ⟨x,y,xb,xy,⟨p,tag,(read p).mpr ⟨(prod p).mpr ⟨y,yl,y,yl,tag⟩,y,yl,tag⟩⟩,?_⟩
  rintro z _ ⟨p',t,pP⟩
  obtain_dep ⟨u,_,uu⟩ := ((read p').mp pP).2
  obtain ⟨yu,zu⟩ := kpair_injective_l M t uu
  exact zu.trans yu.symm

end YesMetaZFC.SetTheory.InnerModel
