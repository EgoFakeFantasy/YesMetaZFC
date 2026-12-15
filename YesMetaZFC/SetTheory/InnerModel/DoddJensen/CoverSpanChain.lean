import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanAnchor

/-! # 双谓词中间层的首投影必须严格高于小窗 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ζ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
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



theoremₛ Dj_bounded_map_d.span_chain_l {t : Core.Domain}
    (h : Dj_bounded_map_d X Y q) (le : M.IsLimitOrdinal η)
    (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q) (ix : M.mem κ X) (ne : ∃ i, M.mem i κ)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (he : M.MemberSubset H E) (gap : Ra_first_gap_d R η X α E T)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (tower : H = E ∨ ∃ b U e D g, ∃ top : Spred_d I b E U e,
      Dj_names_d k ω src top D g ∧
      Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val g))
    (proj : Ra_pr1_d k ω c H θ) : M.mem η θ := by
  rcases KP.ordinal_trichotomy_l k le.1 proj.1 with rfl | lt | gt
  · have rp : M.IsSetRelationOn I R η := ⟨pred.1,fun x y xy =>
      ⟨le.1.transitive _ ze _ (pred.2 x y xy).1,le.1.transitive _ ze _ (pred.2 x y xy).2⟩⟩
    have alg := h.span_algebra_l C hw le.1 lx reg wt part cs ly
      (dj_cofinal_region_l C hw reg wt part cs rel ly) co ix ne
    have board := h.span_current_l Z src dst hw m cl cq ct le lx oa lh ea he gap proj
      (fun _ h => h) (lx.span_index_l Z hw le ht rp) same law
    obtain_dep ⟨D,cell,all⟩ := solid.span_anchor_l Z src hw le lx oa lh ea ze pred amen proj
    have code := dj_span_up_l Z src alg m.source (ja_value_mono_l K ea lx lh)
      (ja_value_trans_l K gap.level) (ja_value_mono_l K gap.above lx gap.level) board cell all tower
    have rx := dj_window_base_mem_l Z le.1 lx pred (ja_value_ordinals_l K le.1 lx _ ze)
    exact (alg.span_parameter_l Z hw le.1 lx h.graph rx code gap).elim
  · exact lt
  · have f := m.span_element_l Z src dst (ja_value_closed_l K oa lh).1 law
    exact (h.span_marker_l C hw src dst le lx reg wt part cs rel ly co oa lh ea ze pred
      m cl cq ct same f amen solid proj gt).elim

end YesMetaZFC.SetTheory.InnerModel
