import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanColumn

/-! # 同高系统与任一真首漏矛盾，不要求目标正则或共尾 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_flame_no_gap_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (rp : M.IsSetRelationOn I R ζ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (he : M.MemberSubset H E) (gap : Ra_first_gap_d R η X α E T)
    (ix : M.mem κ H) (ne : ∃ i, M.mem i κ)
    (sys : Dj_flame_system_d k ω H η Γ)
    (src : Spred_d I c H P V) (ca : M.mem c Γ)
    (tower : H = E ∨ ∃ b U e D g, ∃ top : Spred_d I b E U e,
      Dj_names_d k ω src top D g ∧
      Dj_query_d (smdl_structure_l I (R := V) src.1.2.1)
        (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val g)) : False := by
  have alg := sys.algebra_l Z hw oa lh ca ix ne
  have code := dj_flame_trace_l Z src hw alg (ja_value_trans_l K gap.level) he tower
  have rx := dj_window_base_mem_l Z le.1 lx rp (ja_value_ordinals_l K le.1 lx _ ze)
  have rh := ja_value_mono_l K ea lx lh _ rx
  have test := alg.bounded rh (φ := .mem (.bound 1) (.bound 2)) (.mem ..) ⟨rfl,rfl⟩
    (fun d x _ => M.mem x d) (fun _ => Formula.satisfies_mem_iff ..)
  obtain_dep ⟨i,ie,u,ut,small,miss⟩ := gap.new
  have iX := ja_value_ordinals_l K le.1 lx i ie
  obtain_dep ⟨D,cd,ud⟩ := alg.flame_successor_l Z hw (alg.trans _ rh) test code gap.step ut
  apply miss
  rcases small with ui | us
  · exact alg.flame_column_l Z hw le ht lx ze rp oa lh ea he gap sys ca cd ud iX ui
  · obtain_dep ⟨B,bx,sq⟩ := ja_prod_l k (ja_value_closed_l K le.1 lx).1 iX iX
    exact alg.flame_column_l Z hw le ht lx ze rp oa lh ea he gap sys ca cd ud bx
      (fun p pu => (sq p).mpr (us p pu))

end YesMetaZFC.SetTheory.InnerModel
