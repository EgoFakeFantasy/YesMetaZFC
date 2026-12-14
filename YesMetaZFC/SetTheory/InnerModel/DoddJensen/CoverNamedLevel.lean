import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedTruth

/-! # 读名超幂在原基谓词上的目标层

只对构造层的原基谓词使用其为源域内元素的事实。
不要求复合读名所涉及的附加谓词是该域的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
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

include real rows pick

theoremₛ Dj_table_match_d.every_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (all : ∀ ρ : Env N n, Formula.satisfies ρ φ) (η : Env P n) :
    Formula.satisfies η φ := by
  obtain_dep ⟨ξ,xd,f,fg,rep⟩ := real.common_l Z (fun r => (η.bound r).val)
    (fun r => (η.bound r).property)
  refine rows.total_l Z real pick hp cp xd f fg η rep ?_
  intro i ik
  have fn := fun r => real.functions _ (fg r)
  obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn ik
  let ρ : Env N n := ⟨fun r => ⟨e r,((fn r).bound_l (ie r)).2⟩,fun _ => Classical.choice N.nonempty⟩
  exact ⟨ρ,ie,all ρ⟩

variable {α : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (sv : Rd_entry_d R S m)
include hw oa lx main sv in
/-- 每个目标元素有真实宏层介绍证书，且目标对全部原始运算及谓词切片封闭。 -/
theoremₛ Dj_table_match_d.level_l : Ra_level_d S T := by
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
  apply ra_covered_level_l Z tt (cl.with_pred_l k (main.1.bound_l sv).2)
  intro t ht
  let η : Env P 1 := ⟨fun _ => ⟨t,ht⟩,fun _ => ⟨t,ht⟩⟩
  exact pr_generation_sound_l I Z hw dst tt η
    (rows.every_l Z real pick pr_generation_sigma1_l
      pr_generation_closed_l (pr_generation_total_l I Z hw src oa lx) η)



end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {ω κ A α X c P S C d Q R D F G U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  {low : Spred_d I c X P S} {high : Spred_d I d C Q R} (am : Ra_closed_d P X)
  (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) (kx : M.mem κ X)
  (ax : M.mem A X) (cc : Dj_core_d k ω C)
  (f : Dj_names_d k ω low high D F) (pool : Dj_sigma_pool_d k ω κ c X G)
  (stock : Dj_named_pool_d k ω κ D F C G U)
local_alias "N" => smdl_structure_l I (R := S) low.1.2.1
local_alias "H" => smdl_structure_l I (R := R) high.1.2.1
local_alias "B" => {v // M.mem v X}
local_alias "W" => {v // M.mem v C}
variable {η L ρ : M.Domain} (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X ρ)
  (kp : M.mem κ ρ) (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L)
  (lim : M.IsLimitOrdinal κ)
variable {δ j Y T V m : M.Domain}
  (real : Dj_real_d k κ L δ δ Y j C U T V)
  (main : Dj_principal_d κ δ C U T V m) (choice : Dj_choice_d κ L U)

include hw oa lx am cx cp kx ax cc f pool stock real main ke le ll inc proj kp old lim

/-- 原基与附加谓词分开给定。相同的常值图既与原壳在 κ,κ² 上一致，
又在带基谓词的高层上给出 Σ₁ 初等性和带参数的 Π₂ 保持。 -/
theoremₛ Dj_real_d.named_level_l {β S₀} (ob : M.IsOrdinal β) (ly : Ja_value_d A β C)
    (kc : M.mem κ C) (ac : M.mem A C) (idx : Dj_name_index_d k low κ D F)
    (rel : M.IsSetRelationOn I A κ) (ld : M.IsLimitOrdinal δ) (rs : Rd_entry_d A S₀ j) :
    Dj_choice_d κ L U ∧ Dj_frame_d k κ C δ T m ∧ Rd_entry_d A S₀ m ∧
    (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
    Ra_level_d S₀ T ∧ ∃ e L₀, ∃ src : Spred_d I e C A L₀, ∃ d₀ R₀,
      ∃ dst : Spred_d I d₀ T S₀ R₀, Spred_s1map_d I e L₀ d₀ R₀ m src.1 dst.1 ∧
        Dj_table_push_d k src dst m := by
  have choice := stock.choice_l Z hw oa lx am cx cp kx ax cc f pool ke le ll inc proj kp old ly
  obtain ⟨frame,agree,_⟩ := real.named_code_l Z hw oa lx am cx cp kx ax cc f pool stock
    main choice ob ly kc idx lim.1 ld.1
  have bound : Ra_bounded_d κ A := .inr (by
    intro x xr
    obtain_dep ⟨i,t,it⟩ := rel.1 x xr
    have ht := rel.2 i t ⟨x,it,xr⟩
    exact ⟨i,ht.1,t,ht.2,it⟩)
  have sv := agree A S₀ ac bound rs
  obtain_dep ⟨e,L₀,base⟩ := spred_exists_l I Z ⟨κ,kc⟩ ((ja_value_trans_l K ly) _ ac)
  obtain_dep ⟨e',R₀,dst⟩ := spred_exists_l I Z ⟨δ,(main.1.bound_l frame.move).2⟩
    ((real.trans_l Z) _ (main.1.bound_l sv).2)
  have pick : Dj_table_uniform_d k base κ U := stock.base_l Z hw oa lx am cx cp kx ax cc f pool ly ac base
  have rows : Dj_table_match_d k base dst κ δ U V :=
    fun {_ _} d₁ c₁ {_} x h hu η rep => real.pred_row_l Z ly base choice main sv dst d₁ c₁ x h hu η rep
  exact ⟨choice,frame,sv,agree,rows.level_l Z real main pick hw ob ly sv,
    e,L₀,base,e',R₀,dst,rows.elementary_l Z real main,rows.push_l Z real main pick⟩

end YesMetaZFC.SetTheory.InnerModel
