import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLift

/-! # 逐名读出高层的全部询问真迹 -/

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

theoremₛ Dj_band_read_d.band_read_trace_l (trc : Dj_table_trace_d k src κ E G)
    {n} (h : Fin n → M.Domain) (hu : ∀ i, M.mem (h i) U)
    {V : (Fin n → Y₀) → Prop} (p : Dj_query_d Tgt V) :
    ∃ J, M.mem J E ∧ M.MemberSubset J κ ∧ ∀ i, M.mem i κ → ∀ u : Fin n → Y₀,
      (∀ a, Rd_entry_d i (u a).val (h a)) → (M.mem i J ↔ V u) := by
  obtain ⟨g,gg⟩ := Classical.axiomOfChoice (fun i => dec.band_origin_l Z fn chart (hu i))
  obtain ⟨T,q,read⟩ := dec.read p true
  obtain_dep ⟨J,je,jk,ev⟩ := trc.band_query_l Z src con g (fun r => (gg r).1) q
  refine ⟨J,je,jk,fun i ik u hit => ?_⟩
  obtain ⟨x,dx⟩ := Classical.axiomOfChoice fun a => (gg a).2.1.2.1 i ik
  let l : Fin n → X₀ := fun a => ⟨x a,dec.sub _ (dx a).1⟩
  exact (ev i ik l (fun a => (dx a).2)).trans (read l u (fun a =>
    ⟨(dx a).1,((gg a).2.2 i ik _ (dx a).2 _ (u a).property).mp (hit a)⟩))

theoremₛ Dj_band_read_d.band_lift_trace_l (trc : Dj_table_trace_d k src κ E G) :
    Dj_table_trace_d k dst κ E U := by
  intro n h hu φ hp cp
  let V (u : Fin n → Y₀) := Formula.satisfies
    (⟨u,fun _ => Classical.choice Tgt.nonempty⟩ : Env Tgt n) φ
  have p : Dj_query_d Tgt V := ⟨n,φ,Sum.inl,hp,cp,fun _ => Iff.rfl⟩
  obtain_dep ⟨J,je,jk,ev⟩ := dec.band_read_trace_l Z fn chart con trc h hu p
  exact ⟨J,je,jk,fun i ik ρ hit =>
    (ev i ik ρ.bound hit).trans (Formula.closed_env_l φ cp rfl)⟩

end YesMetaZFC.SetTheory.InnerModel
