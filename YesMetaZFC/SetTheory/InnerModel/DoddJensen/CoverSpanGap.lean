import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanIndex

/-! # 以高层 Π₂ 切片排除共尾小窗的首遗漏，毋需外加同步表 -/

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


theoremₛ Dj_embedding_d.span_bounded_gap_l {ζ} {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (proj : Ra_pr1_d k ω c H τ) (above : M.MemberSubset η τ)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have rp : M.IsSetRelationOn I R η := ⟨pred.1,fun x y xy =>
    ⟨le.1.transitive _ ze _ (pred.2 x y xy).1,le.1.transitive _ ze _ (pred.2 x y xy).2⟩⟩
  have board := (h.span_bounded_l Z hw).span_board_l Z src dst hw m cl cq ct
    le lx gap proj above (lx.span_index_l Z hw le ht rp) same law
  exact h.cofinal_packed_l C hw src le.1 lx reg wt part cs rel ly co ix ne
    ze pred board cell all gap

theoremₛ Dj_embedding_d.span_trace_gap_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (pred : M.IsSetRelationOn I R η)
    (cut : ∀ A B, Rd_entry_d A B q →
      ∃ U V, Rd_entry_d U V q ∧ Ra_cut_d R A U ∧ Ra_cut_d S B V)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (proj : Ra_pr1_d k ω c H τ) (above : M.MemberSubset η τ)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have board := (h.span_bounded_l Z hw).span_board_l Z src dst hw m cl cq ct
    le lx gap proj above (lx.span_index_l Z hw le ht pred) same law
  exact h.cofinal_traces_l C hw src le.1 lx reg wt part cs rel ly co ix ne
    pred cut board cell all gap

end YesMetaZFC.SetTheory.InnerModel
