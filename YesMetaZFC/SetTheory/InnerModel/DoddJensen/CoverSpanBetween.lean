import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanSliceElement

/-! # 用更高层的真实首缺口回收中间层切片 -/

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

theoremₛ Dj_bounded_map_d.span_interval_l (hw : M.IsOmega ω)
    (h : Dj_bounded_map_d X Y q)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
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
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env N n) (ν : Env N₂ n) (par : ∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j)
    {t t'} (ab : Rd_entry_d t t' q) :
    ∃ U U', Rd_entry_d U U' q ∧ M.MemberSubset U t ∧
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) ∧
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ := by
  have tx := (h.graph.bound_l ab).1
  obtain_dep ⟨i,f,ie,fx,inj⟩ := index _ tx
  have sub := ja_value_mono_l K ea lx lh
  obtain_dep ⟨U,ux,ut,uz⟩ := proj.amen_slice_l Z lh src hw (above i ie)
    (fun u uh us => gap.old ie (he _ uh) (.inl us)) ie le lx sub tx fx inj hp cp ξ
  obtain_dep ⟨V,_,uv⟩ := h.graph.2.1 U ux
  exact ⟨U,V,uv,ut,uz,law hp cp ξ ν par (same _ _ ab) (same _ _ uv) uz⟩

end YesMetaZFC.SetTheory.InnerModel
