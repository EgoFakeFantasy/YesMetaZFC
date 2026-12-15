import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanTranslate

/-! # 将共尾低窗的真实代码穿过偏满射送到原始高层 -/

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


theoremₛ dj_span_chart_l {G : M.Domain → Prop} (alg : Rj_algebra_d κ X G)
    (tr : M.TransitiveSet H) (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y) (top : Spred_d I d L Q W)
    (names : Dj_names_d k ω src top A F) (tl : M.TransitiveSet L) (sub : M.MemberSubset X L)
    (native : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val F)) :
    Rj_coded_d X G L := by
  obtain ⟨z,run,fwd,reach,full⟩ := dj_span_gates_l Z src alg tr board cell all top names sub
  obtain_dep ⟨f,fn,π,val,onto,lane⟩ := dj_span_lanes_l Z z run fwd reach full names.sub names.fn names.onto
  have mem := dj_span_translate_l Z src alg board cell top names tl z π run fwd lane
  have old := dj_span_fill_l Z src alg board cell top names native z π run fwd lane
  exact Rj_chart_m.coded_l Z ⟨tl,sub,f,fn,π,val,onto,mem,old⟩

end YesMetaZFC.SetTheory.InnerModel
