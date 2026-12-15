import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowBack

/-! # 高层列的低域部分取回同一个低层代表 -/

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

variable (con : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g)
include con

variable (part : Dj_band_select_d k src κ G)
  (graph : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val F))
include part graph


theoremₛ Dj_band_read_d.band_low_crop_l {h} (hu : M.mem h U) :
    ∃ g, M.mem g G ∧ ∀ i y, Rd_entry_d i y h → M.mem y H → Rd_entry_d i y g := by
  obtain_dep ⟨a,ag,_,read⟩ := dec.band_origin_l Z fn chart hu
  let swap : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  obtain_dep ⟨g,gg,pick⟩ := part.band_query_l Z src con (n := 1)
    (fun _ => a) (fun _ => ag) (graph.rename_l swap)
  refine ⟨g,gg,fun i y iy yh => ?_⟩
  obtain ⟨ik,yc⟩ := ((chart h).mp hu).1.bound_l iy
  obtain_dep ⟨x,xh,ix⟩ := (fn a ag).2.1 i ik
  have xy := (read i ik x ix y yc).mp iy
  let l : X₀ := ⟨x,xh⟩
  obtain ⟨z,iz,xz⟩ := pick i ik (fun _ => l) (fun _ => ix) ⟨⟨y,yh⟩,xy⟩
  have eq : z.val = y := (fn0_function_l k dec.fn).1.2 x z.val y xz xy
  exact eq ▸ iz

end YesMetaZFC.SetTheory.InnerModel
