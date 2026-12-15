import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanBetween

/-! # 中间层二元询问同步，目标仍为原始小窗 -/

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

theoremₛ Dj_bounded_map_d.span_intermediate_l (hw : M.IsOmega ω)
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
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (ν : Env N₂ n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (ν.bound i).val j)
    {U} (read : ∀ x y : N.Domain, M.mem x.val X → M.mem y.val X →
      (Rd_entry_d x.val y.val U ↔ Formula.satisfies ((ρ.push x).push y) φ)) :
    Dj_span_sync_d k ω q U := by
  obtain_dep ⟨J,sq⟩ := KP.kprod_exists_l k L L
  obtain ⟨ψ,ds,cc,turn⟩ := dj_sigma_pairs_l Z hp cp
  obtain_dep ⟨Q₀,cq₀,qj,cut⟩ := cq.amen_cut_l Z hw ct m.target dst (ct.product_l Z hw ct sq) ds cc ν
  obtain ⟨_,test⟩ := turn dst m.target cl ν sq qj cut
  refine ⟨Q₀,cq₀,fun s s' ss => ?_⟩
  obtain_dep ⟨t,t',_,move,p,p'⟩ := h.span_cartesian_l Z (ja_value_closed_l K le.1 lx).1 ss
  obtain_dep ⟨A,B,ab,at',left,right⟩ :=
    h.span_interval_l Z src dst hw le lx lh ea he gap proj above index same law ds cc ρ ν par move
  have bt : M.MemberSubset B t' := fun z hz =>
    ((right ⟨z,m.target _ (m.graph.bound_l (same _ _ ab)).2 _ hz⟩).mp hz).1
  obtain ⟨_,lo⟩ := turn src m.source (ja_value_closed_l K oa lh).1 ρ p at' left
  obtain ⟨_,hi⟩ := turn dst m.target cl ν p' bt right
  refine ⟨A,B,ab,fun x hx y hy => ?_,fun x hx y hy => ?_⟩
  · have sh := (m.graph.bound_l (same _ _ ss)).1
    let u : N.Domain := ⟨x,m.source _ sh _ hx⟩
    let v : N.Domain := ⟨y,m.source _ sh _ hy⟩
    have sx := h.source s (h.graph.bound_l ss).1
    exact (lo u v hx hy).trans (read u v (sx _ hx) (sx _ hy)).symm
  · have sl := (m.graph.bound_l (same _ _ ss)).2
    let u : N₂.Domain := ⟨x,m.target _ sl _ hx⟩
    let v : N₂.Domain := ⟨y,m.target _ sl _ hy⟩
    exact (hi u v hx hy).trans (test u v u.property v.property).symm

end YesMetaZFC.SetTheory.InnerModel
