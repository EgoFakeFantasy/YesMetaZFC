import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalRead

/-! # 共尾小窗的原始名字矛盾，前驱编码不再是外加假设 -/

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
include hw


theoremₛ Dj_embedding_d.cofinal_packed_l {ζ} {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X (Dj_span_sync_d k ω q) T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have alg := h.cofinal_algebra_l C hw oe lx reg wt part cs rel ly co ix ne
  have code := dj_span_read_l Z src alg (ja_value_trans_l K gap.level)
    (ja_value_mono_l K gap.above lx gap.level) board cell all
  exact h.cofinal_bounded_l C hw oe lx reg wt part cs rel ly co ix ne ze pred code gap

theoremₛ Dj_embedding_d.cofinal_traces_l {t : Core.Domain}
    (h : Dj_embedding_d k ω X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (pred : M.IsSetRelationOn I R η)
    (cut : ∀ A B, Rd_entry_d A B q →
      ∃ U V, Rd_entry_d U V q ∧ Ra_cut_d R A U ∧ Ra_cut_d S B V)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X (Dj_span_sync_d k ω q) T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y)
    (gap : Ra_first_gap_d R η X a H T) : False := by
  have alg := h.cofinal_algebra_l C hw oe lx reg wt part cs rel ly co ix ne
  have code := dj_span_read_l Z src alg (ja_value_trans_l K gap.level)
    (ja_value_mono_l K gap.above lx gap.level) board cell all
  exact h.cofinal_gap_l C hw oe lx reg wt part cs rel ly co ix ne pred cut code gap

end YesMetaZFC.SetTheory.InnerModel
