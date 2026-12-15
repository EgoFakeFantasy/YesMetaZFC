import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandDecode

/-! # 沿逐行读名图搬运常值及小域重投影 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {P G C : M.Domain}
variable {src : Spred_d I c H P R} {dst : Spred_d I d C Q S}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
local_alias "Tgt" => smdl_structure_l I (R := S) dst.1.2.1
local_alias "X₀" => {x // M.mem x H}
local_alias "Y₀" => {y // M.mem y C}
variable (dec : Dj_band_read_d k src dst D F)
  (fn : ∀ g, M.mem g G → Fn0_d κ H g)
  (chart : ∀ h, M.mem h U ↔ Fn0_d κ C h ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i κ → ∃ y, M.mem y C ∧ ∃ x, M.mem x H ∧
      Rd_entry_d i y h ∧ Rd_entry_d i x g ∧ Rd_entry_d x y F)

include dec fn chart

theoremₛ Dj_band_read_d.band_constants_l
    (con : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g) :
    ∀ y, M.mem y C → ∃ h, M.mem h U ∧ Rs_const_d κ y h := by
  intro y yc
  obtain_dep ⟨x,xd,xy⟩ := dec.onto y yc
  obtain_dep ⟨g,gg,cg⟩ := con x (dec.sub x xd)
  have leg i z (iz : Rd_entry_d i z g) : M.mem z D :=
    ((fn0_function_l k (fn g gg)).1.2 i x z (cg i ((fn g gg).bound_l iz).1) iz) ▸ xd
  obtain_dep ⟨h,hu,run⟩ := dec.band_decode_l Z fn chart gg leg
  exact ⟨h,hu,fun i ik => (run i x (cg i ik) y yc).mpr xy⟩

theoremₛ Dj_band_read_d.band_project_l (proj : Dj_projectable_d κ E H G) :
    Dj_projectable_d κ E C U := by
  intro p h pe fp hu
  obtain_dep ⟨g,gg,gd,read⟩ := dec.band_origin_l Z fn chart hu
  obtain_dep ⟨g',gg',u,v⟩ := proj p g pe fp gg
  have leg i x (ix : Rd_entry_d i x g') : M.mem x D := by
    obtain_dep ⟨r,_,y,_,_,ry,iy⟩ := v i (u.bound_l ix).1
    exact ((fn0_function_l k u).1.2 i y x iy ix) ▸ (gd.bound_l ry).2
  obtain_dep ⟨h',hu',run⟩ := dec.band_decode_l Z fn chart gg' leg
  refine ⟨h',hu',((chart _).mp hu').1,fun i ik => ?_⟩
  obtain_dep ⟨r,rk,x,_,ir,rx,ix⟩ := v i ik
  obtain_dep ⟨y,yc,xy⟩ := dec.fn.2.1 x (gd.bound_l rx).2
  exact ⟨r,rk,y,yc,ir,(read r rk x rx y yc).mpr xy,(run i x ix y yc).mpr xy⟩

end YesMetaZFC.SetTheory.InnerModel
