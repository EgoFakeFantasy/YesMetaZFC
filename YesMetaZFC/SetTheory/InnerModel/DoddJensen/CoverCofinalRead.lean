import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalCells

/-! # 实际低名询问产生前驱层的传递编码，不要求所有名字都有唯一值 -/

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
include Z


theoremₛ dj_span_read_l {G : M.Domain → Prop}
    (alg : Rj_algebra_d κ X G) (tr : M.TransitiveSet H) (sub : M.MemberSubset X H)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y) :
    Rj_coded_d X G H := by
  obtain_dep ⟨f,fn,π,val,onto,good,bad⟩ := dj_span_total_l Z sub all
  have ran x xx : M.mem (π x) H := (fn.bound_l (val x xx)).2
  have actual := dj_span_cells_l Z src alg tr board cell ran good bad
  have low := dj_span_name_l Z src alg tr board cell
  have match' := board (fun x y => Rd_entry_d x y D) cell
  have old : Rj_rel_d X G (fun x y => π x = y) := by
    have pos := low.and_l alg match'
    have neg := (low.neg_l alg).and_l alg ((alg.id_l Z).graph.flip_l alg)
    apply (pos.or_l alg neg).congr_l
    intro x xx y yx
    constructor
    · rintro (⟨a,e⟩|⟨a,e⟩)
      · exact (good x xx a y (sub y yx)).mp e
      · exact (bad x xx a).trans e
    · intro e
      by_cases a : Dj_span_name_d H D x
      · exact .inl ⟨a,(good x xx a y (sub y yx)).mpr e⟩
      · exact .inr ⟨a,(bad x xx a).symm.trans e⟩
  exact Rj_chart_m.coded_l Z ⟨tr,sub,f,fn,π,val,onto,actual,old⟩

end YesMetaZFC.SetTheory.InnerModel
