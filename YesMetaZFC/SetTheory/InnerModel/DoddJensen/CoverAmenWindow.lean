import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenIdentity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 顺从程序库对原层 Σ₁ 查询封闭

从每一行均成立的存在式，选出沿原种子同时实现见证的一个代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E c₀ E₀ G : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pr : Spred_d I c₀ X P₀ E₀) (amen : Ra_closed_d P₀ X)
  (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c₀ X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
local_alias "U" => smdl_structure_l I (R := E₀) pr.1.2.1
include lx src pr rx in
/-- R 在层内，故任一带 R 的 Σ₁ 查询在 (X,P₀) 上是带参数的 Σ₁ 查询。 -/
theoremₛ dj_amen_translate_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    Dj_query_d U (n := n) (fun x => Formula.satisfies
      (⟨x,fun _ => ⟨R,rx⟩⟩ : Env N n) φ) := by
  induction hp with
  | @bounded n φ hp =>
    obtain ⟨ψ,d,c,test⟩ := dj_predicate_delta_l k hp cp
    let a : Fin (n+1) → Fin n ⊕ B := Fin.cases (.inr ⟨R,rx⟩) Sum.inl
    refine ((dj_amen_pure_l Z lx pr d c).arg_l a).iff_l fun x => ?_
    refine Iff.trans ?_ (test src (ja_value_trans_l K lx) (⟨x,fun _ => ⟨R,rx⟩⟩ : Env N n))
    apply Formula.closed_env_l _ c
    exact funext (Fin.cases rfl (fun _ => rfl))
  | @existsE n φ hp ih =>
    refine (ih cp).exists_l.iff_l fun x => ?_
    rw [Formula.satisfies_exists_iff]
    exact exists_congr fun _ => Formula.closed_env_l φ cp (funext (Fin.cases rfl (fun _ => rfl)))

include hw oa lx src pr amen rx pool sub

/-- 代表库不预设任一集合满足收集；用内部程序统一选择。 -/
theoremₛ Dj_sigma_pool_d.amen_uniform_l {n} (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (all : ∀ i, M.mem i κ → ∃ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ ∃ t, Formula.satisfies (ρ.push t) φ) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∃ ρ : Env N (n+1),
      (∀ r, Rd_entry_d i (ρ.bound r).val (Fin.cases g h r)) ∧ Formula.satisfies ρ φ := by
  let W (x : Fin 2 → B) (y : Fin n → B) :=
    Formula.satisfies ((⟨y,fun _ => x 0⟩ : Env N n).push (x 0)) φ
  let σ : Fin (n+1) → Fin (2+n) :=
    Fin.cases (Fin.castAdd n (0 : Fin 2)) (Fin.natAdd 2)
  have pred : Dj_query_d U (n := 2+n) (fun x =>
      W (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd 2 j))) :=
    ((dj_amen_translate_l Z lx src pr rx hp cp).rename_l σ).iff_l fun _ =>
      Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl)))
  obtain ⟨Q,p,test⟩ := pool.amen_values_l Z hw oa lx pr amen h hg (fun _ => 1) (P := W) pred
  obtain ⟨b,θ,ρ,hp',cp',run⟩ := p.binary_l
  have ex (x : B) (hx : M.mem x.val κ) : ∃ y, Formula.satisfies ((ρ.push x).push y) θ := by
    obtain ⟨ξ,ie,u,s⟩ := all x.val hx
    exact ⟨u,(run x u).mpr ((test _ (fun _ => hx)).mpr
      ⟨ξ.bound,ie,(Formula.closed_env_l _ cp (ρ := ξ.push u) (η := (⟨ξ.bound,fun _ => u⟩ : Env N n).push u) rfl).mp s⟩)⟩
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_select_l Z hw oa lx pr amen rx sub hp' cp' ρ ex
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain_dep ⟨z,zx,iz⟩ := ((pool _).mp gg).1.2.1 i ik
  let x : B := ⟨i,sub i ik⟩
  let u : B := ⟨z,zx⟩
  obtain_dep ⟨y,iy,s⟩ := (test (Fin.cases (n := 1) (motive := fun _ => B) u
    (fun _ => x)) (fun _ => ik)).mp ((run x u).mp (sel x u iz))
  exact ⟨(⟨y,fun _ => u⟩ : Env N n).push u, Fin.cases iz (fun j => iy j),s⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 全坐标真值在原层上的传递 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E c₀ E₀ G L δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pr : Spred_d I c₀ X P₀ E₀) (amen : Ra_closed_d P₀ X)
  (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c₀ X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include lx real choice main sv

include hw oa pr amen rx pool sub in
/-- 不用集合收集把各行见证装进原层：直接选择内部程序的图。 -/
theoremₛ Dj_real_d.amen_total_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    {ξ} (xd : M.mem ξ δ) (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    (η : Env P n) (rep : ∀ r, Dj_realize_d F (h r) ξ (η.bound r).val)
    (all : ∀ i, M.mem i κ → ∃ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ Formula.satisfies ρ φ) :
    Formula.satisfies η φ := by
  induction hp with
  | bounded d =>
    obtain_dep ⟨i,ik,read⟩ := real.pred_row_l Z lx src choice main sv dst d cp xd h hg η rep
    obtain ⟨ρ,values,sat⟩ := all i ik
    exact (read ρ values).mp sat
  | existsE hp ih =>
    obtain_dep ⟨g,gg,wit⟩ := pool.amen_uniform_l Z hw oa lx src pr amen rx sub h hg hp cp (fun i ik => by
      obtain ⟨ρ,values,sat⟩ := all i ik
      exact ⟨ρ,values,(Formula.satisfies_exists_iff ..).mp sat⟩)
    obtain_dep ⟨u,ut,gu⟩ := real.value_l Z ⟨g,ξ,gg,xd⟩
    exact (Formula.satisfies_exists_iff ..).mpr
      ⟨⟨u,ut⟩,ih cp (Fin.cases g h) (Fin.cases gg hg) (η.push ⟨u,ut⟩)
        (Fin.cases gu rep) wit⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 不假定常值像共尾的目标层识别

先转移所有原始运算的存在性，再逐目标元素转移宏层内的生成证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E c₀ E₀ G L δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pr : Spred_d I c₀ X P₀ E₀) (amen : Ra_closed_d P₀ X)
  (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c₀ X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include real main lx choice sv hw oa pr amen rx pool sub

theoremₛ Dj_real_d.amen_every_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (all : ∀ ρ : Env N n, Formula.satisfies ρ φ) (η : Env P n) :
    Formula.satisfies η φ := by
  obtain_dep ⟨ξ,xd,f,fg,rep⟩ := real.common_l Z (fun r => (η.bound r).val)
    (fun r => (η.bound r).property)
  refine real.amen_total_l Z hw oa lx src pr amen rx pool sub choice main sv dst hp cp xd f fg η rep ?_
  intro i ik
  have fn := fun r => real.functions _ (fg r)
  obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn ik
  let ρ : Env N n := ⟨fun r => ⟨e r,((fn r).bound_l (ie r)).2⟩,fun _ => Classical.choice N.nonempty⟩
  exact ⟨ρ,ie,all ρ⟩

include src dst in
/-- 每个目标元素有真实宏层介绍证书，且目标对全部原始运算及谓词切片封闭。 -/
theoremₛ Dj_real_d.amen_level_l : Ra_level_d S T := by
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
      (real.amen_every_l Z hw oa lx src pr amen rx pool sub choice main sv dst hp cf all η)
    have g : Rd_fun_d r a b t z.val :=
      (rd_graph_sat_l k ..).mp ((pr_base_sat_l I k dst tt _ p d).mp sat)
    exact rd_fun_unique_l Z.1 g h ▸ z.property
  apply ra_covered_level_l Z tt (cl.with_pred_l k (main.1.bound_l sv).2)
  intro t ht
  let η : Env P 1 := ⟨fun _ => ⟨t,ht⟩,fun _ => ⟨t,ht⟩⟩
  exact pr_generation_sound_l I Z hw dst tt η
    (real.amen_every_l Z hw oa lx src pr amen rx pool sub choice main sv dst pr_generation_sigma1_l
      pr_generation_closed_l (pr_generation_total_l I Z hw src oa lx) η)

end YesMetaZFC.SetTheory.InnerModel

/-! ## 真主码归约中的 J[S] 窗口与同像

本例特意不把 P 在坍塌层的值冒认成 S。S 是旧构造谓词 R 的像，
得到的是关于 R、S 的 Σ₁ 保持；P 只用于生成代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ j R α X c E η L P N S τ₀ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在投影之下直接用主结构的程序代表。排序参数 R ∈ X；
谓词 P 只须有截面且在 K 中，绝不要求 P ∈ X 或 P = R。 -/
theoremₛ Ra_pr1_d.amen_window_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
    (src : Spred_d I c X P E) (amen : Ra_closed_d P X) (rx : M.mem R X)
    (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η L)
    (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X τ₀) (kp : M.mem κ τ₀)
    (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L) (lim : M.IsLimitOrdinal κ)
    (rel : M.IsSetRelationOn I R κ)
    (s : Dj_frame_d k κ L δ N j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P)
    (ld : M.IsLimitOrdinal δ) (ln : Ra_level_d S N) (rs : Rd_entry_d R S j) :
    ∃ G T F m, Dj_sigma_pool_d k ω κ c X G ∧ Dj_real_d k κ L δ δ N j X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m ∧
      Dj_frame_d k κ X δ T m ∧ Rd_entry_d R S m ∧
      (∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      (∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u N) ∧ Ra_level_d S T ∧
      ∃ d₀ V₀, ∃ base : Spred_d I d₀ X R V₀, ∃ d V, ∃ dst : Spred_d I d T S V, Spred_s1map_d I d₀ V₀ d V m base.1 dst.1 := by
  obtain_dep ⟨G,T,F,m,pool,real,choice,main,lift⟩ :=
    proj.amen_extender_l C hw oa lx src amen rx ke le ll inc kp old lim s kd wf cx cp
  have kx := inc _ (s.inject.1.input_mem_of_pairMember s.move)
  obtain_dep ⟨frame,agree,g,gg,coords⟩ :=
    real.amen_code_l Z main choice hw oa lx src amen rx pool kx lim.1 ld.1
  have bound : Ra_bounded_d κ R := .inr (by
    intro x xr
    obtain_dep ⟨i,t,it⟩ := rel.1 x xr
    have ht := rel.2 i t ⟨x,it,xr⟩
    exact ⟨i,ht.1,t,ht.2,it⟩)
  have sv := agree R S (inc _ (s.inject.1.input_mem_of_pairMember rs)) bound rs
  obtain_dep ⟨d₀,V₀,base⟩ := spred_exists_l I Z ⟨κ,kx⟩ ((ja_value_trans_l K lx) _ rx)
  obtain_dep ⟨d,V,dst⟩ := spred_exists_l I Z ⟨δ,(main.1.bound_l frame.move).2⟩
    ((real.trans_l Z) _ (main.1.bound_l sv).2)
  have level := real.amen_level_l Z hw oa lx base src amen rx pool
    ((ja_value_trans_l K lx) _ kx) choice main sv dst
  exact ⟨G,T,F,m,pool,real,choice,main,lift,frame,sv,agree,
    real.sigma_landing_l Z gg coords hw ld ln level,level,d₀,V₀,base,d,V,dst,
    real.pred_elementary_l Z lx base choice main sv dst⟩

end YesMetaZFC.SetTheory.InnerModel
