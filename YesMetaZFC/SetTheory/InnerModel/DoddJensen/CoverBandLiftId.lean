import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRaised

/-! # 从真正的低层恒等行恢复高层恒等行 -/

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

theoremₛ Dj_band_read_d.band_lift_identity_l (part : Dj_band_select_d k src κ G)
    (id₀ : ∃ h, M.mem h G ∧ ∀ i, M.mem i κ → Rd_entry_d i i h)
    (kc : M.MemberSubset κ C) (idx : Dj_name_index_d k src κ D F) :
    ∃ h, M.mem h U ∧ ∀ i, M.mem i κ → Rd_entry_d i i h := by
  obtain_dep ⟨a,ag,aid⟩ := id₀
  obtain ⟨T,q,read⟩ := idx
  obtain_dep ⟨g,gg,pick⟩ := part.band_query_l Z src con (fun _ => a) (fun _ => ag) q
  have law i (ik : M.mem i κ) : ∃ x, Rd_entry_d i x g ∧ M.mem x D ∧ Rd_entry_d x i F := by
    let l : X₀ := ⟨i,((fn a ag).bound_l (aid i ik)).2⟩
    obtain_dep ⟨y,yd,yi⟩ := dec.onto i (kc i ik)
    let b : X₀ := ⟨y,dec.sub _ yd⟩
    have yes : ∃ x : X₀, T (Fin.cases x (fun _ => l)) :=
      ⟨b,(read (Fin.cases (motive := fun _ => X₀) b (fun _ => l)) ik).mpr ⟨yd,yi⟩⟩
    obtain ⟨x,ix,sat⟩ := pick i ik (fun _ => l) (fun _ => aid i ik) yes
    exact ⟨x.val,ix,(read (Fin.cases (motive := fun _ => X₀) x (fun _ => l)) ik).mp sat⟩
  have leg i x (ix : Rd_entry_d i x g) : M.mem x D := by
    obtain_dep ⟨z,iz,zd,_⟩ := law i ((fn g gg).bound_l ix).1
    exact ((fn0_function_l k (fn g gg)).1.2 i z x iz ix) ▸ zd
  obtain_dep ⟨u,uu,ev⟩ := dec.band_decode_l Z fn chart gg leg
  refine ⟨u,uu,fun i ik => ?_⟩
  obtain_dep ⟨x,ix,_,xi⟩ := law i ik
  exact (ev i x ix i (kc i ik)).mpr xi

end YesMetaZFC.SetTheory.InnerModel
