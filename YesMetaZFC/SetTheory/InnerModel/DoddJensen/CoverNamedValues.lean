import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedPool

/-! # 带名代表的测试及同时取值

所有比较均取自原一份读名图，不要求任何一个高层代表有高层程序。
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

include hw oa lx am f pool stock

/-- 各代表可以在不同坐标处查询。这里的 n、m 仅为给定测试的外层槽数。 -/
theoremₛ Dj_named_pool_d.evaluate_l {n m} (h : Fin n → M.Domain) (hu : ∀ r, M.mem (h r) U)
    (a : Fin n → Fin m) {P₀ : (Fin n → W) → Prop} (p : Dj_query_d H P₀) :
    ∃ T : (Fin m → B) → Prop, Dj_query_d N T ∧ ∀ x : Fin m → B,
      (∀ r, M.mem (x (a r)).val κ) → ∀ y : Fin n → W,
      (∀ r, Rd_entry_d (x (a r)).val (y r).val (h r)) → (T x ↔ P₀ y) := by
  obtain ⟨g,gg⟩ := Classical.axiomOfChoice (fun i => stock.coordinates_l Z (hu i))
  obtain ⟨T,q,read⟩ := f.read p true
  obtain ⟨V,v,ev⟩ := pool.amen_values_l Z hw oa lx low am g (fun i => (gg i).1) a
    (P := fun _ y => T y) (q.rename_l (Fin.natAdd m))
  refine ⟨V,v,fun x kx y ey => (ev x kx).trans ?_⟩
  have law (z : Fin n → B) (ez : ∀ r, Rd_entry_d (x (a r)).val (z r).val (g r)) :
      T z ↔ P₀ y :=
    read z y (fun i => ⟨((gg i).2.1.bound_l (ez i)).2,
      ((gg i).2.2 _ (kx i) _ (ez i) _ (y i).property).mp (ey i)⟩)
  refine ⟨fun ⟨z,ez,yes⟩ => (law _ ez).mp yes,fun yes => ?_⟩
  obtain ⟨u,du⟩ := Classical.axiomOfChoice fun i => (gg i).2.1.2.1 _ (kx i)
  let z : Fin n → B := fun i => ⟨u i,f.sub _ (du i).1⟩
  have ez : ∀ r, Rd_entry_d (x (a r)).val (z r).val (g r) := fun i => (du i).2
  exact ⟨z,ez,(law _ ez).mpr yes⟩

include cx cp kx ax cc

/-- 不要求原高层具有收集公理。先在低层选出合法名程序，再作实际复合。 -/
theoremₛ Dj_named_pool_d.select_l {n} (h : Fin n → M.Domain) (hu : ∀ r, M.mem (h r) U)
    {P₀ : (Fin (n+1) → W) → Prop} (p : Dj_query_d H P₀)
    (tot : ∀ i, M.mem i κ → ∀ y : Fin n → W,
      (∀ r, Rd_entry_d i (y r).val (h r)) → ∃ z, P₀ (Fin.cases z y)) :
    ∃ a, M.mem a U ∧ ∀ i, M.mem i κ → ∀ y : Fin (n+1) → W,
      (∀ r, Rd_entry_d i (y r).val (Fin.cases a h r)) → P₀ y := by
  obtain ⟨g,gg⟩ := Classical.axiomOfChoice (fun r => stock.coordinates_l Z (hu r))
  obtain ⟨T,q,read⟩ := f.read p true
  let Y (x : Fin 2 → B) (y : Fin n → B) := M.mem (x 0).val D ∧ T (Fin.cases (x 0) y)
  let first : Fin 2 := 0
  let σ : Fin (n+1) → Fin (2+n) := Fin.cases (Fin.castAdd n first) (Fin.natAdd 2)
  have pred : Dj_query_d N (n := 2+n) (fun x =>
      Y (fun i => x (Fin.castAdd n i)) (fun i => x (Fin.natAdd 2 i))) := by
    refine ((f.legal.rename_l (fun _ => Fin.castAdd n first)).conj_l (q.rename_l σ)).iff_l
      fun x => and_congr_right fun _ => ?_
    exact Iff.of_eq (congrArg T (funext (Fin.cases rfl (fun _ => rfl))))
  obtain ⟨V,v,ev⟩ := pool.amen_values_l Z hw oa lx low am g (fun i => (gg i).1)
    (fun _ => (1 : Fin 2)) (P := Y) pred
  obtain ⟨b,θ,ρ,hp,cp',run⟩ := v.binary_l
  have sub := ja_value_trans_l K lx κ kx
  have all (x : B) (ik : M.mem x.val κ) : ∃ t, Formula.satisfies ((ρ.push x).push t) θ := by
    obtain ⟨u,du⟩ := Classical.axiomOfChoice fun i => (gg i).2.1.2.1 x.val ik
    obtain ⟨w,dw⟩ := Classical.axiomOfChoice fun i => f.fn.2.1 _ (du i).1
    let y : Fin n → W := fun i => ⟨w i,(dw i).1⟩
    let r : Fin n → B := fun i => ⟨u i,f.sub _ (du i).1⟩
    obtain ⟨z,s⟩ := tot _ ik y (fun i =>
      ((gg i).2.2 _ ik _ (du i).2 _ (dw i).1).mpr (dw i).2)
    obtain_dep ⟨t,td,tz⟩ := f.onto z.val z.property
    let a : B := ⟨t,f.sub _ td⟩
    refine ⟨a,(run x a).mpr ((ev _ (fun _ => ik)).mpr ⟨r,fun i => (du i).2,td,?_⟩)⟩
    exact (read (Fin.cases (motive := fun _ => B) a r) (Fin.cases (motive := fun _ => W) z y)
      (Fin.cases ⟨td,tz⟩ (fun i => ⟨(du i).1,(dw i).2⟩))).mpr s
  obtain_dep ⟨g',g'g,sel⟩ := pool.amen_select_l Z hw oa lx low am ax sub hp cp' ρ all
  have law i x (ix : Rd_entry_d i x g') :
      ∃ z : Fin n → B, (∀ r, Rd_entry_d i (z r).val (g r)) ∧
        M.mem x D ∧ T (Fin.cases (⟨x,(((pool _).mp g'g).1.bound_l ix).2⟩ : B) z) := by
    obtain ⟨ik,xx⟩ := ((pool _).mp g'g).1.bound_l ix
    exact (ev _ (fun _ => ik)).mp ((run ⟨i,sub _ ik⟩ ⟨x,xx⟩).mp (sel _ _ ix))
  have leg i x (ix : Rd_entry_d i x g') : M.mem x D := by
    obtain ⟨_,_,xd,_⟩ := law _ _ ix
    exact xd
  obtain_dep ⟨a,au,out⟩ := stock.promote_l Z hw oa lx am cx cp kx cc f pool g'g leg
  refine ⟨a,au,fun i ik y iy => ?_⟩
  obtain_dep ⟨x,xx,ix⟩ := ((pool _).mp g'g).1.2.1 i ik
  obtain ⟨z,iz,xd,ok⟩ := law i x ix
  exact (read (Fin.cases (motive := fun _ => B) (⟨x,xx⟩ : B) z) y (Fin.cases
    ⟨xd,(out i x ix _ (y 0).property).mp (iy 0)⟩
    (fun r => ⟨((gg r).2.1.bound_l (iz r)).2,
      ((gg r).2.2 i ik _ (iz r) _ (y r.succ).property).mp (iy r.succ)⟩))).mp ok

end YesMetaZFC.SetTheory.InnerModel
