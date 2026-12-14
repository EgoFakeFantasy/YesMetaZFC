import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedRows

/-! # 读名长超幂的完整二元关系和良基坍塌

同坐标的值不足以定义长幂。先将所有比较在 κ² 上一次收回 E，
再借用原始长良基性坍塌全部内部程序，包括不是标准有限的程序。
-/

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

include hw oa lx am f pool stock ke le ll inc proj kp old lim

theoremₛ Dj_named_pool_d.compare_l {r t} (ru : M.mem r U) (tu : M.mem t U)
    (V : M.Domain → M.Domain → Prop)
    (p : Dj_query_d H (n := 2) (fun x => V (x 0).val (x 1).val)) :
    Dj_matrix_in_d κ L (Dj_apply_d r t V) := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K lx) κ
    (inc κ (ja_value_ordinals_l K le.1 ll κ ke))
  let h : Fin 2 → M.Domain := Fin.cases r (fun _ => t)
  let a : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  obtain ⟨T,q,read⟩ := stock.evaluate_l Z hw oa lx am f pool h
    (Fin.cases ru (fun _ => tu)) a p
  obtain_dep ⟨D',dl,_,test⟩ := proj.amen_matrix_l Z lx low hw kp old ke le ll inc oa lim
    (P := fun x y => T (Fin.cases y (fun _ => x))) (q.iff_l fun x => by
      have e : (Fin.cases (x 0) (fun _ => x 1) : Fin 2 → B) = x := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
      exact Iff.of_eq (congrArg T e.symm))
  refine ⟨D',dl,fun i ik l lk => ?_⟩
  let u : B := ⟨i,sub i ik⟩
  let v : B := ⟨l,sub l lk⟩
  let s : Fin 2 → B := Fin.cases v (fun _ => u)
  have law x y (ix : Rd_entry_d i x r) (ly : Rd_entry_d l y t) :
      Rd_entry_d i l D' ↔ V x y := by
    let b : Fin 2 → W := Fin.cases ⟨x,(((stock r).mp ru).1.bound_l ix).2⟩
      (fun _ => ⟨y,(((stock t).mp tu).1.bound_l ly).2⟩)
    exact (test u v ik lk).trans (read s (Fin.cases ik (fun _ => lk)) b
      (Fin.cases ix (fun _ => ly)))
  constructor
  · intro yes
    obtain_dep ⟨x,_,ix⟩ := ((stock r).mp ru).1.2.1 i ik
    obtain_dep ⟨y,_,ly⟩ := ((stock t).mp tu).1.2.1 l lk
    exact ⟨x,y,ix,ly,(law x y ix ly).mp yes⟩
  · rintro ⟨x,y,ix,ly,ok⟩
    exact (law x y ix ly).mpr ok

include cx cp kx ax cc

theoremₛ Dj_named_pool_d.real_l {A' β δ j Y T V} (ly : Ja_value_d A' β C)
    (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ) (raw : Dj_ext_raw_d k κ δ j U T V) :
    Dj_real_d k κ L δ δ Y j C U T V := by
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  obtain_dep ⟨u,v,ul,vl,fu,fv,hit⟩ := ja_coordinates_l Z hw le.1 ll lim kl
  have joint : Dj_directed_d κ δ j := fun _ _ => s.combine_l Z ul vl fu fv hit
  refine ⟨⟨s,fun _ h => h,⟨κ,kd⟩,joint,fun r ru => ((stock r).mp ru).1,
    fun _ _ ru tu => stock.compare_l Z hw oa lx am f pool ke le ll inc proj kp old lim ru tu Eq ?_,
    fun _ _ ru tu => stock.compare_l Z hw oa lx am f pool ke le ll inc proj kp old lim ru tu M.mem ?_⟩,
    stock.project_l Z hw oa lx am cx cp kx ax cc f pool inc,
    stock.distinct_l Z hw oa lx am cx cp kx ax cc f pool ly,raw⟩
  · let p : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
    have d₀ : p.IsDelta0 := .atom ..
    have c₀ : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    exact (dj_amen_pure_l Z ly high d₀ c₀).iff_l fun _ =>
      Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  · let p : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have d₀ : p.IsDelta0 := .mem ..
    have c₀ : p.FreeClosed := ⟨rfl,rfl⟩
    exact (dj_amen_pure_l Z ly high d₀ c₀).iff_l fun _ => Formula.satisfies_mem_iff ..

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {ω κ A α X c P S C d Q R D F G U : M.Domain}
variable (C₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C₀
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

include hw oa lx am cx cp kx ax cc f pool stock ke le ll inc proj kp old lim

/-- 对每一有效复合读名图，均可沿同一 j 得到高层的真实长幂，
不要求全部高层集合已有高层 Σ₁ 码。 -/
theoremₛ Dj_named_pool_d.collapse_l {A' β δ j Y} (ly : Ja_value_d A' β C) (kc : M.mem κ C)
    (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) : ∃ T V m,
    Dj_real_d k κ L δ δ Y j C U T V ∧ Dj_principal_d κ δ C U T V m := by
  obtain_dep ⟨T,V,raw⟩ := wf.program_raw_l C₀ hw cc (ja_value_trans_l K ly) kc
    (G := U) (fun h hu => ⟨((stock h).mp hu).1,((stock h).mp hu).2.1⟩)
  have real := stock.real_l Z hw oa lx am cx cp kx ax cc f pool ke le ll inc proj kp old lim ly s kd raw
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ yc =>
    stock.constant_l Z hw oa lx am cx cp kx ax cc f pool yc)
  exact ⟨T,V,m,real,main⟩

end YesMetaZFC.SetTheory.InnerModel
