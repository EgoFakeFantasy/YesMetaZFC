import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSelect

/-! # Transfer of the pointwise small-image bound through indexed unique names -/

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


theoremₛ Dj_bounded_map_d.span_hit_l
    (m : Dj_bounded_map_d H L j) (cl : Dj_core_d k ω L)
    (small : Dj_hit_d k ω μ j σ)
    (bh : M.mem B H) (sh : M.mem σ H) (fh : M.mem f H)
    (inj : M.IsSetInjectionFromTo I f B σ)
    (cp : Dj_core_d k ω P)
    (names : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → ∃ t u,
      M.mem t B ∧ Rd_entry_d t u j ∧ Rd_entry_d u y P ∧
        ∀ z, M.mem z L → Rd_entry_d u z P → z = y) :
    Dj_hit_d k ω μ j η := by
  obtain_dep ⟨U,cu,sm,hit⟩ := small
  obtain_dep ⟨A,al,ba⟩ := m.graph.2.1 B bh
  obtain_dep ⟨S,_,ss⟩ := m.graph.2.1 σ sh
  obtain_dep ⟨g,gl,fg⟩ := m.graph.2.1 f fh
  let ρ (x y z : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)),fun _ => x⟩
  have law := m.delta (φ := co_inj0_m (.newest : Term 3) (.bound 1) (.bound 2))
    (co_inj0_delta_l ..) (by simp -implicitDefEqProofs)
    (ρ B σ f) (ρ A S g) (Fin.cases ba (Fin.cases ss (fun _ => fg)))
  simp only [co_inj0_sat_l Z.1,co_inj0_iff_l k] at law
  have gi : M.IsSetInjectionFromTo I g A S := law.mp inj
  obtain_dep ⟨D,cd,sd,store⟩ := dj_span_select_l C hw
    (cl.transitive_l Z al) (cl.transitive_l Z gl) cp cl cu gi sm
  refine ⟨D,cd,sd,?_⟩
  intro x xe y xy
  obtain_dep ⟨t,u,tb,tu,uy,unique⟩ := names x xe y xy
  obtain_dep ⟨v,vs,tv⟩ := inj.1.2.2 t tb
  obtain_dep ⟨w,_,vw⟩ := m.graph.2.1 v (m.source _ sh _ vs)
  exact store y (m.graph.bound_l xy).2 u ((m.member_l tu ba).mp tb) w (hit _ vs _ vw)
    ((m.span_entry_l Z tu vw fg).mp tv) uy unique

end YesMetaZFC.SetTheory.InnerModel
