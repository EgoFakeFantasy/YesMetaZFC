import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowKnown
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenProgram

/-! # 任意真低参数与唯一内码闭合出的 rudimentary 运算 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (sx : Spred_d I c X U R)
local_alias "N" => smdl_structure_l I (R := R) sx.1.2.1

include sx

theoremₛ dj_window_known_arg_l
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (sub : M.MemberSubset B X) (nb : M.MemberSubset ω B) (px : M.mem p X)
    {x : M.Domain} (arg : M.mem x B ∨ x = p) :
    Dj_window_known_d k ω c X B p x := by
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have hp : φ.IsDelta0 := .atom ..
  have cp : φ.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  obtain ⟨o,ex⟩ : ∃ o : Option {y : N.Domain // M.mem y.val B},
      (dj_window_slot_d ⟨p,px⟩ o).val = x := by
    rcases arg with xb | rfl
    · exact ⟨some ⟨⟨x,sub x xb⟩,xb⟩,rfl⟩
    · exact ⟨none,rfl⟩
  apply dj_window_known_l Z sx hw tx sub nb px
  refine ⟨2,pr_base_m φ,Fin.cases (.inl 0) (fun _ => .inr o),
    .bounded (.pure hp),pr_base_closed_l φ cp,fun z => ?_⟩
  rw [pr_base_sat_l I k sx tx _ _ hp]
  refine (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).trans ?_
  exact iff_of_eq (congrArg (fun y => (z 0).val = y) ex)

theoremₛ Dj_window_known_d.equal_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d U X) (sub : M.MemberSubset B X)
    (cl : Rd_closed_d B) (nb : M.MemberSubset ω B) (px : M.mem p X)
    {x : M.Domain} (xh : M.mem x X) (q : Dj_window_known_d k ω c X B p x) :
    Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 1)
      (fun z => z 0 = ⟨x,xh⟩) :=
  (q.syntax_l Z sx hw oa lx amen sub cl nb px).iff_l fun _ =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theoremₛ dj_window_local_rud_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d U X) (sub : M.MemberSubset B X)
    (cl : Rd_closed_d B) (nb : M.MemberSubset ω B) (px : M.mem p X)
    (h : ∀ x, M.mem x W ↔ M.mem x X ∧ Dj_window_known_d k ω c X B p x) :
    Rd_closed_d W := by
  intro e a b v aw bw vw t graph
  obtain ⟨ax,ka⟩ := (h a).mp aw
  obtain ⟨bx,kb⟩ := (h b).mp bw
  obtain ⟨vx,kv⟩ := (h v).mp vw
  refine (h t).mpr ⟨(ja_value_closed_l K oa lx).1 e a b v ax bx vx t graph,?_⟩
  let φ : Formula 1 4 := rd_graph_m e (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have hp : φ.IsDelta0 := rd_graph_delta_l ..
  have cp : φ.FreeClosed := rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl
  have tx := ja_value_trans_l K lx
  have q : Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 4)
      (fun z => Rd_fun_d e (z 0).val (z 1).val (z 2).val (z 3).val) := by
    refine ⟨4,pr_base_m φ,Sum.inl,.bounded (.pure hp),pr_base_closed_l φ cp,fun z => ?_⟩
    rw [pr_base_sat_l I k sx tx _ _ hp]
    exact rd_graph_sat_l k ..
  have u := q.plug_l (ka.equal_l Z sx hw oa lx amen sub cl nb px ax)
  have v' := u.plug_l (kb.equal_l Z sx hw oa lx amen sub cl nb px bx)
  have w := v'.plug_l (kv.equal_l Z sx hw oa lx amen sub cl nb px vx)
  refine dj_window_known_l Z sx hw tx sub nb px (w.iff_l ?_)
  intro z
  change Rd_fun_d e a b v (z 0).val ↔ _
  exact ⟨fun hz => rd_fun_unique_l Z.1 hz graph,fun he => he.symm ▸ graph⟩

end YesMetaZFC.SetTheory.InnerModel
