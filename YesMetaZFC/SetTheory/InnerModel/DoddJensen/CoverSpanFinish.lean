import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanStage

/-! # 一阶投影等于低窗高度的两种矛盾 -/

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
variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include hw


theoremₛ Dj_embedding_d.span_master_gap_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (pred : M.IsSetRelationOn I R η)
    (rh : M.mem R H)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (proj : Ra_pr1_d k ω c H η)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (gap : Ra_first_gap_d R η X a H T) (amen : Ra_closed_d P H)
    (ph : M.mem p H) (names : Ra_r1_gen_d k ω c H η p) : False := by
  obtain_dep ⟨Q',master⟩ := ra_mc_exists_l Z (c := c) (C := H) (ρ := η) (p := p) hw
  have sub : M.MemberSubset η H := fun i ie =>
    ja_value_ordinals_l K gap.ordinal gap.level i (gap.above _ ie)
  obtain_dep ⟨β,B,c',S',red⟩ := ra_r1_exists_l Z hw gap.ordinal gap.level sub proj master
  have cells := red.span_cells_l Z src hw le lx gap amen ph names
  exact h.span_named_gap_l C hw src dst le ht lx reg wt part cs rel ly co ix ne pred
    (.inr rh) m cl cq ct proj same law cells gap

theoremₛ Dj_embedding_d.span_first_gap_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (pred : M.IsSetRelationOn I R η) (base : Spred_d I c H R V)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (proj : Ra_pr1_d k ω c H η)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env (smdl_structure_l I (R := V) base.1.2.1) n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : (smdl_structure_l I (R := V) base.1.2.1).Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have cells := proj.span_base_names_l Z hw le lx ht gap pred base
  exact h.span_named_gap_l C hw base dst le ht lx reg wt part cs rel ly co ix ne pred
    (.inl rfl) m cl cq ct proj same law cells gap

end YesMetaZFC.SetTheory.InnerModel
