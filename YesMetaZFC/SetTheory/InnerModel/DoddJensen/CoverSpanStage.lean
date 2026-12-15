import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanLift

/-! # 基谓词亦为查询，无需低窗携带整份基关系 -/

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


theoremₛ Dj_embedding_d.span_named_gap_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (pred : M.IsSetRelationOn I R η)
    (mark : R = P ∨ M.mem R H)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (proj : Ra_pr1_d k ω c H η)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (names : ∃ D, Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have alg := h.cofinal_algebra_l C hw le.1 lx reg wt part cs rel ly co ix ne
  have sub : M.MemberSubset R X := by
    intro z zr
    obtain_dep ⟨x,y,tag⟩ := pred.1 z zr
    obtain ⟨xe,ye⟩ := pred.2 x y ⟨z,tag,zr⟩
    exact alg.pair (ja_value_ordinals_l K le.1 lx x xe) (ja_value_ordinals_l K le.1 lx y ye) tag
  have low := h.span_bounded_l Z hw
  have board := low.span_board_l Z src dst hw m cl cq ct le lx gap proj
    (fun _ t => t) (lx.span_index_l Z hw le ht pred) same law
  obtain_dep ⟨D,cell,all⟩ := names
  have code := dj_span_read_l Z src alg m.source (ja_value_mono_l K gap.above lx gap.level)
    board cell all
  exact alg.span_failure_l Z hw le.1 lx low.graph sub
    (board (fun x _ => M.mem x R) (dj_span_query_base_l Z src m.source mark)) code gap

end YesMetaZFC.SetTheory.InnerModel
