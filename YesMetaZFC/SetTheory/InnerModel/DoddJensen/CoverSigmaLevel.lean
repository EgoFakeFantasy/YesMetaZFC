import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaReflect
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 不假定常值像共尾的目标层识别

先转移所有原始运算的存在性，再逐目标元素转移宏层内的生成证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include real main lx choice sv hw oa pool sub

theoremₛ Dj_real_d.pred_every_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (all : ∀ ρ : Env N n, Formula.satisfies ρ φ) (η : Env P n) :
    Formula.satisfies η φ := by
  obtain_dep ⟨ξ,xd,f,fg,rep⟩ := real.common_l Z (fun r => (η.bound r).val)
    (fun r => (η.bound r).property)
  refine real.sigma_total_l Z hw oa lx src pool sub choice main sv dst hp cp xd f fg η rep ?_
  intro i ik
  have fn := fun r => real.functions _ (fg r)
  obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn ik
  let ρ : Env N n := ⟨fun r => ⟨e r,((fn r).bound_l (ie r)).2⟩,fun _ => Classical.choice N.nonempty⟩
  exact ⟨ρ,ie,all ρ⟩

include src dst in
/-- 每个目标元素有真实宏层介绍证书，且目标对全部原始运算及谓词切片封闭。 -/
theoremₛ Dj_real_d.sigma_level_l : Ra_level_d S T := by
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
      (real.pred_every_l Z hw oa lx src pool sub choice main sv dst hp cf all η)
    have g : Rd_fun_d r a b t z.val :=
      (rd_graph_sat_l k ..).mp ((pr_base_sat_l I k dst tt _ p d).mp sat)
    exact rd_fun_unique_l Z.1 g h ▸ z.property
  apply ra_covered_level_l Z tt (cl.with_pred_l k (main.1.bound_l sv).2)
  intro t ht
  let η : Env P 1 := ⟨fun _ => ⟨t,ht⟩,fun _ => ⟨t,ht⟩⟩
  exact pr_generation_sound_l I Z hw dst tt η
    (real.pred_every_l Z hw oa lx src pool sub choice main sv dst pr_generation_sigma1_l
      pr_generation_closed_l (pr_generation_total_l I Z hw src oa lx) η)

end YesMetaZFC.SetTheory.InnerModel
