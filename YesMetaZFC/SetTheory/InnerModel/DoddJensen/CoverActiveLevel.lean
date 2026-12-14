import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveColor

/-! # 长幂坍塌上的外部测度层

这里不要求测度是层内元素。每个目标参数用有界公式读取其谓词截面，
并用逐行的真实选择及生成证书辨认目标层，不以 cofinality 代替。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R D D' E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (main : Dj_principal_d κ δ X G T F m)
  (pick : Dj_table_uniform_d k src κ G) (rows : Dj_table_match_d k src dst κ δ G F)


include real pick rows in
/-- 外部谓词的每个截面均由原层的真实选择传给同一目标载体。 -/
theoremₛ Dj_table_match_d.active_level_l {α} (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) : Ra_level_d S T := by
  have tx := ja_value_trans_l K lx
  have tt := real.trans_l Z
  have cl : Rd_closed_d T := by
    intro r a b t at' bt ht y h
    let p : Formula 1 4 := rd_graph_m r (.bound 1) (.bound 2) (.bound 3) .newest
    have d : p.IsDelta0 := rd_graph_delta_l ..
    have cp : p.FreeClosed := rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl
    let φ : Formula 1 3 := .existsE (pr_base_m p)
    have hp : Pr_sigma1_d φ := .existsE (.bounded (.pure d))
    have cf : φ.FreeClosed := pr_base_closed_l p cp
    have all (ρ : Env N 3) : Formula.satisfies ρ φ := by
      obtain_dep ⟨u,hx,ru⟩ := (ja_value_closed_l K oa lx).1.exists_l k r (ρ.bound 0).property
        (ρ.bound 1).property (ρ.bound 2).property
      refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨u,hx⟩,(pr_base_sat_l I k src tx _ p d).mpr ?_⟩
      exact (rd_graph_sat_l k ..).mpr ru
    let η : Env P 3 := ⟨Fin.cases ⟨a,at'⟩ (Fin.cases ⟨b,bt⟩ (fun _ => ⟨t,ht⟩)),fun _ => ⟨a,at'⟩⟩
    obtain ⟨z,sat⟩ := (Formula.satisfies_exists_iff ..).mp
      (rows.every_l Z real pick hp cf all η)
    have g : Rd_fun_d r a b t z.val :=
      (rd_graph_sat_l k ..).mp ((pr_base_sat_l I k dst tt _ p d).mp sat)
    exact rd_fun_unique_l Z.1 g h ▸ z.property
  have closed : Ra_closed_d S T := by
    refine ⟨cl,?_⟩
    intro x xt y cut
    let φ : Formula 1 1 := .existsE (pr_cut_m (.bound 1) .newest)
    have hp : Pr_sigma1_d φ := .existsE (.bounded (.cut ..))
    have cf : φ.FreeClosed := pr_cut_closed_l _ _ rfl rfl
    have all (ρ : Env N 1) : Formula.satisfies ρ φ := by
      obtain_dep ⟨u,cu⟩ := ra_cut_exists_l k R (ρ.bound 0).val
      have ux := (ja_value_closed_l K oa lx).2 _ (ρ.bound 0).property _ cu
      refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨u,ux⟩,?_⟩
      exact (pr_cut_term_sat_l I k src tx _ _ _).mpr cu
    let η : Env P 1 := ⟨fun _ => ⟨x,xt⟩,fun _ => ⟨x,xt⟩⟩
    obtain ⟨z,hz⟩ := (Formula.satisfies_exists_iff ..).mp
      (rows.every_l Z real pick hp cf all η)
    have cz : Ra_cut_d S x z.val := (pr_cut_term_sat_l I k dst tt _ _ _).mp hz
    exact ra_cut_unique_l Z.1 cz cut ▸ z.property
  apply ra_covered_level_l Z tt closed
  intro t ht
  let η : Env P 1 := ⟨fun _ => ⟨t,ht⟩,fun _ => ⟨t,ht⟩⟩
  exact pr_generation_sound_l I Z hw dst tt η
    (rows.every_l Z real pick pr_generation_sigma1_l
      pr_generation_closed_l (pr_generation_total_l I Z hw src oa lx) η)

end YesMetaZFC.SetTheory.InnerModel
