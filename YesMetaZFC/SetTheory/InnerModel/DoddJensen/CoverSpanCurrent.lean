import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSlices

/-! # 仅由中间层高图取得任意静参的实际低窗询问 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include Z

theoremₛ Dj_bounded_map_d.span_current_l (hw : M.IsOmega ω)
    (h : Dj_bounded_map_d X Y q) (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (he : M.MemberSubset H E) (gap : Ra_first_gap_d R η X α E T) (proj : Ra_pr1_d k ω c H τ)
    (above : M.MemberSubset η τ)
    (index : ∀ u, M.mem u X → ∃ i f, M.mem i η ∧ M.mem f X ∧
      M.IsSetInjectionFromTo I f u i)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (T₀ : M.Domain → M.Domain → Prop)
    (ask : Dj_query_d N (n := 2) (fun x => T₀ (x 0).val (x 1).val)) :
    Rj_rel_d X (Dj_span_sync_d k ω q) T₀ := by
  have sub := ja_value_mono_l K ea lx lh
  obtain_dep ⟨U,uu⟩ := ask.span_question_l Z src hw m.source sub
  let flip : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  obtain ⟨n,φ,ρ,hp,cp,turn⟩ := (ask.rename_l flip).binary_l
  have ex : ∀ i : Fin n, ∃ y : N₂.Domain, Rd_entry_d (ρ.bound i).val y.val j := by
    intro i
    obtain_dep ⟨y,yl,py⟩ := m.graph.2.1 _ (ρ.bound i).property
    exact ⟨⟨y,yl⟩,py⟩
  let ν : Env N₂ n := ⟨fun i => Classical.choose (ex i),fun _ => Classical.choice N₂.nonempty⟩
  have par : ∀ i, Rd_entry_d (ρ.bound i).val (ν.bound i).val j := fun i => Classical.choose_spec (ex i)
  refine ⟨U,h.span_intermediate_l Z src dst hw m cl cq ct le lx oa lh ea he gap proj above index same law hp cp ρ ν par ?_,uu⟩
  intro x y xx yx
  exact (uu _ xx _ yx).trans (turn x y).symm

end YesMetaZFC.SetTheory.InnerModel
