import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLiftChoose

/-! # 高层条件选择和真实统一化 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable {P G : M.Domain}

theoremₛ Dj_band_select_d.band_pick_l (src : Spred_d I c H P R)
    (part : Dj_band_select_d k src κ G) : Dj_table_uniform_d k src κ G := by
  intro n h hg φ hp cp all
  obtain_dep ⟨g,gg,pick⟩ := part hp cp h hg
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain ⟨ρ,hit,trial⟩ := all i ik
  obtain ⟨x,ix,yes⟩ := pick i ik ρ hit ((Formula.satisfies_exists_iff ..).mpr trial)
  exact ⟨ρ.push x,Fin.cases ix hit,yes⟩

variable {C : M.Domain}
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

theoremₛ Dj_band_read_d.band_lift_select_l (part : Dj_band_select_d k src κ G) :
    Dj_band_select_d k dst κ U := by
  intro n φ hp cp h hu
  let V (u : Fin (n+1) → Y₀) := Formula.satisfies
    (⟨u,fun _ => Classical.choice Tgt.nonempty⟩ : Env Tgt (n+1)) φ
  have p : Dj_query_d Tgt V := ⟨n+1,φ,Sum.inl,hp,cp,fun _ => Iff.rfl⟩
  obtain_dep ⟨a,au,ev⟩ := dec.band_read_select_l Z fn chart con part h hu p
  refine ⟨a,au,fun i ik ξ hit active => ?_⟩
  have eq (x : Y₀) : V (Fin.cases x ξ.bound) ↔ Formula.satisfies (ξ.push x) φ :=
    Formula.closed_env_l φ cp (funext (Fin.cases rfl (fun _ => rfl)))
  obtain ⟨y,yes⟩ := (Formula.satisfies_exists_iff ..).mp active
  obtain ⟨x,ix,ok⟩ := ev i ik ξ.bound hit ⟨y,(eq y).mpr yes⟩
  exact ⟨x,ix,(eq x).mp ok⟩

/-- 行解码后的库存仍有下一轮需要的常值、重投影、Σ₁ 迹与条件选值；
因此还给出原有的统一化合同，不必另要 K 中的函数图或候选全域良基。 -/
theoremₛ Dj_band_read_d.band_lift_l
    (proj : Dj_projectable_d κ E H G)
    (trc : Dj_table_trace_d k src κ E G)
    (part : Dj_band_select_d k src κ G) :
    (∀ a, M.mem a C → ∃ g, M.mem g U ∧ Rs_const_d κ a g) ∧
    Dj_projectable_d κ E C U ∧ Dj_table_trace_d k dst κ E U ∧
    Dj_band_select_d k dst κ U ∧ Dj_table_uniform_d k dst κ U := by
  have sel : Dj_band_select_d k dst κ U := dec.band_lift_select_l Z fn chart con part
  exact ⟨dec.band_constants_l Z fn chart con,dec.band_project_l Z fn chart proj,
    dec.band_lift_trace_l Z fn chart con trc,sel,sel.band_pick_l Z dst⟩

end YesMetaZFC.SetTheory.InnerModel
