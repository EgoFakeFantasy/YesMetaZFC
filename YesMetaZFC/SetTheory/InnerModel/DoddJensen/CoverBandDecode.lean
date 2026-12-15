import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandQuery

/-! # 去掉核心模型归属的逐行读名与反投 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
/-- 纯语义引理的参数表：读名图及其定义域是原模型的集合，
只保留给定询问所需的双向读取，不附加任何 K 归属。 -/
structure Dj_band_read_d (k : M.Models KP) {H c P R C d Q S : M.Domain}
    (src : Spred_d (kp_pair_l k) c H P R) (dst : Spred_d (kp_pair_l k) d C Q S)
    (D F : M.Domain) : Prop where
  sub : M.MemberSubset D H
  fn : Fn0_d D C F
  onto : ∀ y, M.mem y C → ∃ x, M.mem x D ∧ Rd_entry_d x y F
  legal : Dj_query_d (smdl_structure_l (kp_pair_l k) (R := R) src.1.2.1)
    (n := 1) (fun z => M.mem (z 0).val D)
  read : ∀ {n} {V : (Fin n → {y // M.mem y C}) → Prop},
    Dj_query_d (smdl_structure_l (kp_pair_l k) (R := S) dst.1.2.1) V →
    ∀ o, ∃ T : (Fin n → {x // M.mem x H}) → Prop,
      Dj_query_d (smdl_structure_l (kp_pair_l k) (R := R) src.1.2.1) T ∧
      ∀ (x : Fin n → {x // M.mem x H}) (y : Fin n → {y // M.mem y C}),
        (∀ i, M.mem (x i).val D ∧ Rd_entry_d (x i).val (y i).val F) →
        (T x ↔ Ra_fq_sign_d o (V y))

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
theoremₛ Dj_names_d.band_read_l (n : Dj_names_d k ω src dst D F) :
    Dj_band_read_d k src dst D F := ⟨n.sub,n.fn,n.onto,n.legal,n.read⟩

variable (dec : Dj_band_read_d k src dst D F)
  (fn : ∀ g, M.mem g G → Fn0_d κ H g)
  (chart : ∀ h, M.mem h U ↔ Fn0_d κ C h ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i κ → ∃ y, M.mem y C ∧ ∃ x, M.mem x H ∧
      Rd_entry_d i y h ∧ Rd_entry_d i x g ∧ Rd_entry_d x y F)

private theoremₛ dj_band_retarget_l (gg : Fn0_d κ H g)
    (leg : ∀ i x, Rd_entry_d i x g → M.mem x D) : Fn0_d κ D g := by
  refine ⟨?_,?_,fun i _ x _ y _ ix iy => (fn0_function_l k gg).1.2 i x y ix iy⟩
  · intro t tg
    obtain_dep ⟨i,ik,x,_,tag⟩ := gg.1 t tg
    exact ⟨i,ik,x,leg i x ⟨t,tag,tg⟩,tag⟩
  · intro i ik
    obtain_dep ⟨x,_,ix⟩ := gg.2.1 i ik
    exact ⟨x,leg i x ix,ix⟩

include dec fn chart

theoremₛ Dj_band_read_d.band_origin_l {h} (hu : M.mem h U) :
    ∃ g, M.mem g G ∧ Fn0_d κ D g ∧ ∀ i, M.mem i κ → ∀ x, Rd_entry_d i x g →
      ∀ y, M.mem y C → (Rd_entry_d i y h ↔ Rd_entry_d x y F) := by
  obtain_dep ⟨fh,g,gg,row⟩ := (chart h).mp hu
  have fg := fn g gg
  have hit i (ik : M.mem i κ) x (ix : Rd_entry_d i x g) :
      ∃ y, Rd_entry_d i y h ∧ Rd_entry_d x y F := by
    obtain_dep ⟨y,_,r,_,iy,ir,ry⟩ := row i ik
    obtain rfl := (fn0_function_l k fg).1.2 i r x ir ix
    exact ⟨y,iy,ry⟩
  have gd : Fn0_d κ D g := by
    refine dj_band_retarget_l Z fg (fun i x ix => ?_)
    obtain_dep ⟨_,_,xy⟩ := hit i (fg.bound_l ix).1 x ix
    exact (dec.fn.bound_l xy).1
  refine ⟨g,gg,gd,fun i ik x ix y _ => ?_⟩
  obtain_dep ⟨z,iz,xz⟩ := hit i ik x ix
  exact ⟨fun iy => ((fn0_function_l k fh).1.2 i z y iz iy) ▸ xz,
    fun xy => ((fn0_function_l k dec.fn).1.2 x z y xz xy) ▸ iz⟩

theoremₛ Dj_band_read_d.band_decode_l {g} (gg : M.mem g G)
    (leg : ∀ i x, Rd_entry_d i x g → M.mem x D) :
    ∃ h, M.mem h U ∧ ∀ i x, Rd_entry_d i x g → ∀ y, M.mem y C →
      (Rd_entry_d i y h ↔ Rd_entry_d x y F) := by
  have gd : Fn0_d κ D g := dj_band_retarget_l Z (fn g gg) leg
  obtain_dep ⟨h,cp⟩ := cp0_exists_l k gd dec.fn
  refine ⟨h,(chart h).mpr ⟨cp.1,g,gg,?_⟩,fun _ _ ix _ _ => cp.value_l gd dec.fn ix⟩
  intro i ik
  obtain_dep ⟨x,xd,ix⟩ := gd.2.1 i ik
  obtain_dep ⟨y,yc,xy⟩ := dec.fn.2.1 x xd
  exact ⟨y,yc,x,dec.sub x xd,(cp.value_l gd dec.fn ix).mpr xy,ix,xy⟩

end YesMetaZFC.SetTheory.InnerModel
