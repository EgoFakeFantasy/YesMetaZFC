import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedValues

/-! # 代表重编址、常值、恒等与外延区分

高层程序无需存在。恒等性指真正高值 i 而非替它命名的低值。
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

include hw oa lx am cx cp kx ax cc f pool stock

theoremₛ Dj_named_pool_d.project_l {L} (inc : M.MemberSubset L X) :
    Dj_projectable_d κ L C U := by
  intro p h pl fn hu
  obtain_dep ⟨g,gg,gd,read⟩ := stock.coordinates_l Z hu
  obtain_dep ⟨g',gg',u,v⟩ := pool.amen_reindex_l Z hw oa lx low am ax
    (ja_value_trans_l K lx _ kx) inc p g pl fn gg
  have leg i x (ix : Rd_entry_d i x g') : M.mem x D := by
    obtain_dep ⟨r,_,y,_,_,ry,iy⟩ := v i (u.bound_l ix).1
    exact ((fn0_function_l k u).1.2 i y x iy ix) ▸ (gd.bound_l ry).2
  obtain_dep ⟨h',hu',run⟩ := stock.promote_l Z hw oa lx am cx cp kx cc f pool gg' leg
  refine ⟨h',hu',((stock _).mp hu').1,fun i ik => ?_⟩
  obtain_dep ⟨r,rk,x,_,ir,rx,ix⟩ := v i ik
  obtain_dep ⟨y,yc,xy⟩ := f.fn.2.1 x (gd.bound_l rx).2
  exact ⟨r,rk,y,yc,ir,(read r rk x rx y yc).mpr xy,(run i x ix y yc).mpr xy⟩

theoremₛ Dj_named_pool_d.constant_l {y} (yc : M.mem y C) :
    ∃ h, M.mem h U ∧ Rs_const_d κ y h := by
  obtain_dep ⟨x,xd,xy⟩ := f.onto y yc
  obtain_dep ⟨g,gg,con⟩ := pool.amen_constant_l Z hw oa lx low am ax
    (ja_value_trans_l K lx _ kx) (f.sub x xd)
  have ug := ((pool _).mp gg).1
  have leg i z (iz : Rd_entry_d i z g) : M.mem z D :=
    ((fn0_function_l k ug).1.2 i x z (con i (ug.bound_l iz).1) iz) ▸ xd
  obtain_dep ⟨h,hu,run⟩ := stock.promote_l Z hw oa lx am cx cp kx cc f pool gg leg
  exact ⟨h,hu,fun i ik => (run i x (con i ik) y yc).mpr xy⟩

theoremₛ Dj_named_pool_d.identity_l (kc : M.MemberSubset κ C)
    (idx : Dj_name_index_d k low κ D F) :
    ∃ h, M.mem h U ∧ ∀ i, M.mem i κ → Rd_entry_d i i h := by
  obtain ⟨T,q,read⟩ := idx
  have sub := ja_value_trans_l K lx _ kx
  let Y (x y : B) := T (Fin.cases y (fun _ => x))
  have pred : Dj_query_d N (n := 2) (fun t => Y (t 1) (t 0)) :=
    q.iff_l fun t => Iff.of_eq (congrArg T (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_witness_l Z hw oa lx low am ax sub (P := Y) pred (by
    intro x xk
    obtain_dep ⟨y,yd,yx⟩ := f.onto x.val (kc _ xk)
    let z : B := ⟨y,f.sub _ yd⟩
    exact ⟨z,(read (Fin.cases (motive := fun _ => B) z (fun _ => x)) xk).mpr ⟨yd,yx⟩⟩)
  have ug := ((pool _).mp gg).1
  have law i x (ix : Rd_entry_d i x g) : M.mem x D ∧ Rd_entry_d x i F := by
    obtain ⟨ik,xx⟩ := ug.bound_l ix
    let a : B := ⟨i,sub _ ik⟩
    let b : B := ⟨x,xx⟩
    exact (read (Fin.cases (motive := fun _ => B) b (fun _ => a)) ik).mp (sel a b ix)
  obtain_dep ⟨h,hu,run⟩ := stock.promote_l Z hw oa lx am cx cp kx cc f pool gg
    (fun i x ix => (law i x ix).1)
  refine ⟨h,hu,fun i ik => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := ug.2.1 i ik
  exact (run i x ix i (kc i ik)).mpr (law i x ix).2

theoremₛ Dj_named_pool_d.distinct_l {β A'} (ly : Ja_value_d A' β C) :
    Dj_distinguish_d U := by
  intro a b au bu
  let φ : Formula 1 3 := .imp (.iff (.mem (.bound 0) (.bound 1)) (.mem (.bound 0) (.bound 2)))
    (Formula.extensionalEq (.bound 1) (.bound 2))
  have d₀ : φ.IsDelta0 := .imp (.iff (.mem ..) (.mem ..)) (.atom ..)
  have c₀ : φ.FreeClosed :=
    ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  let V (v : Fin 3 → W) := (M.mem (v 0).val (v 1).val ↔ M.mem (v 0).val (v 2).val) →
    (v 1).val = (v 2).val
  have pred : Dj_query_d H V := by
    refine (dj_amen_pure_l Z ly high d₀ c₀).iff_l fun _ => ?_
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let h : Fin 2 → M.Domain := Fin.cases a (fun _ => b)
  have tr := ja_value_trans_l K ly
  obtain_dep ⟨r,ru,sel⟩ := stock.select_l Z hw oa lx am cx cp kx ax cc f pool h
    (Fin.cases au (fun _ => bu)) pred (by
      intro i ik y _
      by_cases eq : (y 0).val = (y 1).val
      · exact ⟨y 0,fun _ => eq⟩
      apply Classical.byContradiction
      intro no
      apply eq
      refine Z.1.eq_of_same_members _ _ fun z => ⟨fun zx => ?_,fun zy => ?_⟩
      · exact Classical.byContradiction fun bad =>
          no ⟨⟨z,tr _ (y 0).property _ zx⟩,fun e => False.elim (bad (e.mp zx))⟩
      · exact Classical.byContradiction fun bad =>
          no ⟨⟨z,tr _ (y 1).property _ zy⟩,fun e => False.elim (bad (e.mpr zy))⟩)
  refine ⟨r,ru,fun i x y z ix iy iz => ?_⟩
  let v : Fin 3 → W := Fin.cases ⟨z,(((stock _).mp ru).1.bound_l iz).2⟩
    (Fin.cases ⟨x,(((stock _).mp au).1.bound_l ix).2⟩ (fun _ => ⟨y,(((stock _).mp bu).1.bound_l iy).2⟩))
  exact sel _ (((stock _).mp ru).1.bound_l iz).1 v (Fin.cases iz (Fin.cases ix (fun _ => iy)))

end YesMetaZFC.SetTheory.InnerModel
