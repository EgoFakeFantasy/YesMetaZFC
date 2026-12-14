import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaValues

/-! # 换种子、区分和常值

三个操作全在同一份 Σ₁ 代表库上进行，侧参数取自前驱层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw oa lx src pool sub

theoremₛ Dj_sigma_pool_d.constant_l {x} (hx : M.mem x X) :
    ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
  let p : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have d : p.IsDelta0 := .atom ..
  have c : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  let σ : Fin 2 → Fin 2 ⊕ B := Fin.cases (.inl 0) (fun _ => .inr ⟨x,hx⟩)
  have pred : Dj_query_d N (n := 2) (fun v => (v 0).val = x) :=
    ((dj_sigma_pure_l Z lx src d c).arg_l σ).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨g,gg,test⟩ := pool.witness_l Z hw oa lx src sub (P := fun _ y => y.val = x)
    pred (fun _ _ => ⟨⟨x,hx⟩,rfl⟩)
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain_dep ⟨y,yx,iy⟩ := ((pool g).mp gg).1.2.1 i ik
  have eq : y = x := test ⟨i,sub i ik⟩ ⟨y,yx⟩ iy
  exact eq ▸ iy

theoremₛ Dj_sigma_pool_d.reindex_l (inc : M.MemberSubset L X) :
    Dj_projectable_d κ L X G := by
  intro p f pl fp fg
  obtain ⟨Q,q,read⟩ := pool.query_l Z hw oa lx src fg
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have d : φ.IsDelta0 := rd_entry0_delta_l ..
  have c : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Fin 3 → Fin 3 ⊕ B :=
    Fin.cases (.inl 2) (Fin.cases (.inl 0) (fun _ => .inr ⟨p,inc _ pl⟩))
  have test : Dj_query_d N (n := 3) (fun v => Rd_entry_d (v 2).val (v 0).val p) :=
    ((dj_sigma_pure_l Z lx src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  let t : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 1)
  let P (x y : B) := ∃ z : B, Rd_entry_d x.val z.val p ∧ Q (Fin.cases z (fun _ => y))
  have pred : Dj_query_d N (n := 2) (fun v => P (v 1) (v 0)) := by
    refine (test.conj_l (q.rename_l t)).exists_l.iff_l fun v => exists_congr fun z => ?_
    exact and_congr Iff.rfl (Iff.of_eq (congrArg Q (funext (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨g,gg,sel⟩ := pool.witness_l Z hw oa lx src sub (P := P) pred (by
    intro x hx
    obtain_dep ⟨r,rk,xr⟩ := fp.2.1 x.val hx
    obtain_dep ⟨y,yx,ry⟩ := ((pool f).mp fg).1.2.1 r rk
    exact ⟨⟨y,yx⟩,⟨r,sub _ rk⟩,xr,(read _ rk).mpr ry⟩)
  have fn := ((pool g).mp gg).1
  refine ⟨g,gg,fn,fun i ik => ?_⟩
  obtain_dep ⟨y,yx,iy⟩ := fn.2.1 i ik
  obtain_dep ⟨z,iz,tz⟩ := sel ⟨i,sub i ik⟩ ⟨y,yx⟩ iy
  have zk := (fp.bound_l iz).2
  exact ⟨z.val,zk,y,yx,iz,(read _ zk).mp tz,iy⟩

theoremₛ Dj_sigma_pool_d.distinguish_l : Dj_distinguish_d G := by
  intro f g fg gg
  let φ : Formula 1 4 := .imp (.iff (.mem (.bound 0) (.bound 2)) (.mem (.bound 0) (.bound 3)))
    (Formula.extensionalEq (.bound 2) (.bound 3))
  have d : φ.IsDelta0 := .imp (.iff (.mem ..) (.mem ..)) (.atom ..)
  have c : φ.FreeClosed :=
    ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  let W (v y : Fin 2 → B) := (M.mem (v 0).val (y 0).val ↔ M.mem (v 0).val (y 1).val) →
    (y 0).val = (y 1).val
  have pred : Dj_query_d N (n := 4) (fun v =>
      W (fun i => v (Fin.castAdd 2 i)) (fun j => v (Fin.natAdd 2 j))) := by
    refine (dj_sigma_pure_l Z lx src d c).iff_l fun v => ?_
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  obtain ⟨Q,q,read⟩ := pool.values_l Z hw oa lx src h (Fin.cases fg (fun _ => gg))
    (fun _ => (1 : Fin 2)) (P := W) pred
  obtain ⟨b,θ,ρ,hp,cp,run⟩ := q.binary_l
  have tr := ja_value_trans_l K lx
  have ff := ((pool f).mp fg).1
  have gf := ((pool g).mp gg).1
  obtain_dep ⟨r,rg,test⟩ := pool.select_l Z hw oa lx src sub hp cp ρ (by
    intro i ik
    obtain_dep ⟨x,xx,ix⟩ := ff.2.1 i.val ik
    obtain_dep ⟨y,yx,iy⟩ := gf.2.1 i.val ik
    let a : Fin 2 → B := Fin.cases ⟨x,xx⟩ (fun _ => ⟨y,yx⟩)
    have pick (v : B) (w : (M.mem v.val x ↔ M.mem v.val y) → x = y) :
        Formula.satisfies ((ρ.push i).push v) θ :=
      (run i v).mpr ((read (Fin.cases (n := 1) (motive := fun _ => B) v (fun _ => i)) (fun _ => ik)).mpr
        ⟨a,Fin.cases ix (fun _ => iy),w⟩)
    by_cases eq : x = y
    · exact ⟨i,pick i (fun _ => eq)⟩
    apply Classical.byContradiction
    intro no
    apply eq
    refine Z.1.eq_of_same_members x y (fun z => ⟨fun zx => ?_,fun zy => ?_⟩)
    · exact Classical.byContradiction fun bad =>
        no ⟨⟨z,tr _ xx _ zx⟩,pick _ (fun same => False.elim (bad (same.mp zx)))⟩
    · exact Classical.byContradiction fun bad =>
        no ⟨⟨z,tr _ yx _ zy⟩,pick _ (fun same => False.elim (bad (same.mpr zy)))⟩)
  refine ⟨r,rg,fun i x y z ix iy iz => ?_⟩
  have ik := (ff.bound_l ix).1
  let a : B := ⟨i,sub _ ik⟩
  let b' : B := ⟨z,(((pool r).mp rg).1.bound_l iz).2⟩
  obtain_dep ⟨v,iv,yes⟩ := (read (Fin.cases (n := 1) (motive := fun _ => B) b' (fun _ => a)) (fun _ => ik)).mp
    ((run a b').mp (test a b' iz))
  have ex : (v 0).val = x := (fn0_function_l k ff).1.2 i _ _ (iv 0) ix
  have ey : (v 1).val = y := (fn0_function_l k gf).1.2 i _ _ (iv 1) iy
  exact ex ▸ ey ▸ yes

end YesMetaZFC.SetTheory.InnerModel
