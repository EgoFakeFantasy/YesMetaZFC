import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenValues
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaWindow

/-! # Σ₁ 代表的有界选择

有界式的真值迹先回到早层；随后用该迹守卫同一放大查询。
空纤维上仍有值，不需在前驱层中收集所有真见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G η L τ₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X) (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

include hw oa lx amen pool in
private theoremₛ dj_amen_truth_l {n : Nat} (h : Fin n → M.Domain) (hg : ∀ j, M.mem (h j) G)
    {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed) :
    ∃ (d : Nat) (ψ : Formula 1 (d+1)) (ρ : Env N d), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ x : B, M.mem x.val κ → (Formula.satisfies (ρ.push x) ψ ↔ Dj_point_d h φ x.val) := by
  let W := fun (_ : Fin 1 → B) (y : Fin n → B) =>
    Formula.satisfies (⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩ : Env M n) φ
  have pred := (dj_amen_pure_l Z lx src hp cp).rename_l (Fin.natAdd 1)
  obtain ⟨Q,p,read⟩ := pool.amen_values_l Z hw oa lx src amen h hg (fun _ => 0) (P := W) pred
  obtain ⟨d,ψ,ρ,hp',cp',run⟩ := p.unary_l
  refine ⟨d,ψ,ρ,hp',cp',fun x hx => (run x).trans ((read _ (fun _ => hx)).trans ?_)⟩
  constructor
  · rintro ⟨y,t,r⟩
    exact ⟨fun i => (y i).val,t,(Formula.closed_env_l φ cp
      (ρ := ⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩) (η := ⟨fun i => (y i).val,fun _ => x.val⟩) rfl).mp r⟩
  · rintro ⟨y,t,r⟩
    refine ⟨fun j => ⟨y j,(((pool _).mp (hg j)).1.bound_l (t j)).2⟩,t,?_⟩
    exact (Formula.closed_env_l φ cp (ρ := ⟨y,fun _ => x.val⟩) (η := ⟨y,fun _ => Classical.choice M.nonempty⟩) rfl).mp r

include lx in
private theoremₛ dj_amen_guard_l {n : Nat} {φ : Formula 1 (n+1)}
    (hp : φ.IsDelta0) (cp : φ.FreeClosed) (D : B) :
    Dj_query_d N (n := 2+n) (fun x => M.mem (x (Fin.castAdd n (1 : Fin 2))).val D.val → Formula.satisfies
      ((⟨fun i => (x (Fin.natAdd 2 i)).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push
        (x (Fin.castAdd n (0 : Fin 2))).val) φ) := by
  let ψ : Formula 1 (n+3) := .imp (.mem (.bound 0) (.bound 1)) φ.weaken.weaken
  have dc : ψ.IsDelta0 := .imp (.mem ..) ((hp.bind_l (fun i => .bound i.succ)).bind_l (fun i => .bound i.succ))
  have ce : ψ.FreeClosed :=
    ⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_weaken _).mpr ((Definitional.Formula.freeClosed_weaken _).mpr cp)⟩
  let σ : Fin (n+3) → Fin (2+n) ⊕ B :=
    Fin.cases (.inl (Fin.castAdd n (1 : Fin 2))) (Fin.cases (.inr D) (Fin.cases (.inl (Fin.castAdd n (0 : Fin 2))) (fun j => .inl (Fin.natAdd 2 j))))
  refine ((dj_amen_pure_l Z lx src dc ce).arg_l σ).iff_l fun x => ?_
  simp only [ψ,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Definitional.Formula.weaken,
    Formula.satisfies_rename]
  refine imp_congr_right fun _ => Formula.closed_env_l φ cp ?_
  exact funext (Fin.cases rfl (fun _ => rfl))

variable (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η L)
  (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X τ₀) (kp : M.mem κ τ₀)
  (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L)
include hw oa lx src amen rx pool ke le ll inc proj kp old

/-- 真值集属于较早的层，而所选的函数不要求在 X 内。 -/
theoremₛ Dj_sigma_pool_d.amen_choice_l : Dj_choice_d κ L G := by
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  have tx := ja_value_trans_l K lx
  have ax := inc
  have sub : M.MemberSubset κ X := tx _ (ax _ kl)
  have tr {n} (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G) {φ : Formula 1 n}
      (d : φ.IsDelta0) (c : φ.FreeClosed) :
      ∃ S, M.mem S L ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ Dj_point_d h φ i := by
    obtain ⟨b,ψ,ρ,hp,cp,read⟩ := dj_amen_truth_l Z hw oa lx src amen pool h hg d c
    obtain_dep ⟨S,sl,sk,test⟩ := proj.amen_formula_l Z lx src hw kp old hp cp ρ
    have iff (i) (ik : M.mem i κ) : M.mem i S ↔ Dj_point_d h φ i :=
      (test ⟨i,sub i ik⟩ ik).trans (read _ ik)
    exact ⟨S,sl,fun i => ⟨fun hi => ⟨sk i hi,(iff i (sk i hi)).mp hi⟩,fun h => (iff i h.1).mpr h.2⟩⟩
  refine ⟨tr,?_⟩
  intro n h hg t ht φ d c
  have fn := fun j => ((pool _).mp (hg j)).1
  let ψ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have hp : ψ.IsDelta0 := .conj (.mem ..) d
  have cp : ψ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,c⟩
  obtain_dep ⟨D,dl,read⟩ := tr h hg (.existsMem t d) ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,c⟩)
  let W (x : Fin 2 → B) (y : Fin n → B) := M.mem (x 1).val D → Formula.satisfies
    ((⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push (x 0).val) ψ
  obtain ⟨Q,p,test⟩ := pool.amen_values_l Z hw oa lx src amen h hg (fun _ => 1)
    (P := W) (dj_amen_guard_l Z lx src hp cp ⟨D,ax _ dl⟩)
  obtain ⟨b,θ,ρ,hp',cp',run⟩ := p.binary_l
  have all (x : B) (hx : M.mem x.val κ) : ∃ y, Formula.satisfies ((ρ.push x).push y) θ := by
    obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn hx
    let y : Fin n → B := fun j => ⟨e j,((fn j).bound_l (ie j)).2⟩
    let ξ : Env M n := ⟨e,fun _ => Classical.choice M.nonempty⟩
    have yes : ∃ z : B, M.mem x.val D → Formula.satisfies (ξ.push z.val) ψ := by
      by_cases xd : M.mem x.val D
      · have v := (dj_point_env_l fn hx e ie _).mp ((read x.val).mp xd).2
        have a := (Formula.closed_env_l _ ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,c⟩)
          (ρ := ⟨e,fun _ => x.val⟩) (η := ξ) rfl).mp v
        obtain_dep ⟨z,zt,ok⟩ := (Formula.satisfies_existsMem_iff ..).mp a
        have tl : M.mem (t.eval ξ) X := by
          cases t with
          | bound j => exact ((fn j).bound_l (ie j)).2
          | free j => cases ht
        refine ⟨⟨z,tx _ tl _ zt⟩,fun _ => ?_⟩
        simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
          Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
        exact ⟨zt,ok⟩
      · exact ⟨x,fun h => False.elim (xd h)⟩
    obtain_dep ⟨z,s⟩ := yes
    exact ⟨z,(run x z).mpr ((test _ (fun _ => hx)).mpr ⟨y,ie,s⟩)⟩
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_select_l Z hw oa lx src amen rx sub hp' cp' ρ all
  refine ⟨g,gg,fun i ik yes => ?_⟩
  obtain_dep ⟨z,zx,iz⟩ := ((pool _).mp gg).1.2.1 i ik
  let x : B := ⟨i,sub i ik⟩
  let u : B := ⟨z,zx⟩
  obtain_dep ⟨y,iy,s⟩ := (test (Fin.cases (n := 1) (motive := fun _ => B) u (fun _ => x)) (fun _ => ik)).mp ((run x u).mp (sel x u iz))
  refine ⟨Fin.cases z (fun j => (y j).val), Fin.cases iz (fun j => iy j),?_⟩
  refine (Formula.closed_env_l ψ cp (ρ := (⟨fun j => (y j).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push z) ?_).mp (s ((read i).mpr ⟨ik,yes⟩))
  exact funext (Fin.cases rfl (fun _ => rfl))

end YesMetaZFC.SetTheory.InnerModel

/-! ## 新代表的二元比较矩阵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G η L τ₀ f g : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X)
  (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η L)
  (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X τ₀) (kp : M.mem κ τ₀)
  (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L) (lim : M.IsLimitOrdinal κ)
  (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw oa lx src amen ke le ll inc proj kp old lim pool

/-- 种子可变，故一定在完整的 κ² 上判定，不能用同一行上的比较代替。 -/
theoremₛ Dj_sigma_pool_d.amen_compare_l (fg : M.mem f G) (gg : M.mem g G)
    (P : M.Domain → M.Domain → Prop)
    (p : Dj_query_d N (n := 2) (fun x => P (x 0).val (x 1).val)) :
    Dj_matrix_in_d κ L (Dj_apply_d f g P) := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K lx) κ
    (inc κ (ja_value_ordinals_l K le.1 ll κ ke))
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  let a : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  let W := fun (_ : Fin 2 → B) (y : Fin 2 → B) => P (y 0).val (y 1).val
  obtain ⟨Q,q,read⟩ := pool.amen_values_l Z hw oa lx src amen h
    (Fin.cases fg (fun _ => gg)) a (P := W) (p.rename_l (Fin.natAdd 2))
  obtain_dep ⟨D,dl,_,test⟩ := proj.amen_matrix_l Z lx src hw kp old ke le ll inc oa lim
    (P := fun x y => Q (Fin.cases y (fun _ => x))) (q.iff_l fun x => by
      have e : (Fin.cases (x 0) (fun _ => x 1) : Fin 2 → B) = x := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
      exact Iff.of_eq (congrArg Q e.symm))
  refine ⟨D,dl,fun i ik l lk => ?_⟩
  let u : B := ⟨i,sub i ik⟩
  let v : B := ⟨l,sub l lk⟩
  let t : Fin 2 → B := Fin.cases v (fun _ => u)
  refine (test u v ik lk).trans ((read t (Fin.cases ik (fun _ => lk))).trans ?_)
  constructor
  · rintro ⟨y,r,ok⟩
    exact ⟨(y 0).val,(y 1).val,r 0,r 1,ok⟩
  · rintro ⟨x,y,ix,ly,ok⟩
    let b : Fin 2 → B := Fin.cases ⟨x,(((pool f).mp fg).1.bound_l ix).2⟩
      (fun _ => ⟨y,(((pool g).mp gg).1.bound_l ly).2⟩)
    exact ⟨b,Fin.cases ix (fun _ => ly),ok⟩

theoremₛ Dj_sigma_pool_d.amen_extender_l {δ j T}
    (s : Dj_frame_d k κ L δ T j) (kd : M.mem κ δ) :
    Dj_ext_d k κ L δ δ T j X G := by
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  obtain_dep ⟨u,v,ul,vl,fu,fv,hit⟩ := ja_coordinates_l Z hw le.1 ll lim kl
  have joint : Dj_directed_d κ δ j := fun _ _ => s.combine_l Z ul vl fu fv hit
  refine ⟨s,fun _ h => h,⟨κ,kd⟩,joint,fun f fg => ((pool f).mp fg).1,
    fun f g fg gg => pool.amen_compare_l Z hw oa lx src amen ke le ll inc proj kp old lim fg gg Eq ?_,
    fun f g fg gg => pool.amen_compare_l Z hw oa lx src amen ke le ll inc proj kp old lim fg gg M.mem ?_⟩
  · let p : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
    have d : p.IsDelta0 := .atom ..
    have c : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    exact (dj_amen_pure_l Z lx src d c).iff_l fun _ =>
      Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  · let p : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have d : p.IsDelta0 := .mem ..
    have c : p.FreeClosed := ⟨rfl,rfl⟩
    exact (dj_amen_pure_l Z lx src d c).iff_l fun _ => Formula.satisfies_mem_iff ..

end YesMetaZFC.SetTheory.InnerModel

/-! # 换种子、区分和常值

三个操作全在同一份 Σ₁ 代表库上进行，侧参数取自前驱层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G L : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X) (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw oa lx src amen rx pool sub

theoremₛ Dj_sigma_pool_d.amen_constant_l {x} (hx : M.mem x X) :
    ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
  let p : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have d : p.IsDelta0 := .atom ..
  have c : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  let σ : Fin 2 → Fin 2 ⊕ B := Fin.cases (.inl 0) (fun _ => .inr ⟨x,hx⟩)
  have pred : Dj_query_d N (n := 2) (fun v => (v 0).val = x) :=
    ((dj_amen_pure_l Z lx src d c).arg_l σ).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨g,gg,test⟩ := pool.amen_witness_l Z hw oa lx src amen rx sub (P := fun _ y => y.val = x)
    pred (fun _ _ => ⟨⟨x,hx⟩,rfl⟩)
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain_dep ⟨y,yx,iy⟩ := ((pool g).mp gg).1.2.1 i ik
  have eq : y = x := test ⟨i,sub i ik⟩ ⟨y,yx⟩ iy
  exact eq ▸ iy

theoremₛ Dj_sigma_pool_d.amen_reindex_l (inc : M.MemberSubset L X) :
    Dj_projectable_d κ L X G := by
  intro p f pl fp fg
  obtain ⟨Q,q,read⟩ := pool.amen_query_l Z hw oa lx src amen fg
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have d : φ.IsDelta0 := rd_entry0_delta_l ..
  have c : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Fin 3 → Fin 3 ⊕ B :=
    Fin.cases (.inl 2) (Fin.cases (.inl 0) (fun _ => .inr ⟨p,inc _ pl⟩))
  have test : Dj_query_d N (n := 3) (fun v => Rd_entry_d (v 2).val (v 0).val p) :=
    ((dj_amen_pure_l Z lx src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  let t : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 1)
  let P (x y : B) := ∃ z : B, Rd_entry_d x.val z.val p ∧ Q (Fin.cases z (fun _ => y))
  have pred : Dj_query_d N (n := 2) (fun v => P (v 1) (v 0)) := by
    refine (test.conj_l (q.rename_l t)).exists_l.iff_l fun v => exists_congr fun z => ?_
    exact and_congr Iff.rfl (Iff.of_eq (congrArg Q (funext (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_witness_l Z hw oa lx src amen rx sub (P := P) pred (by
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

theoremₛ Dj_sigma_pool_d.amen_distinguish_l : Dj_distinguish_d G := by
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
    refine (dj_amen_pure_l Z lx src d c).iff_l fun v => ?_
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  obtain ⟨Q,q,read⟩ := pool.amen_values_l Z hw oa lx src amen h (Fin.cases fg (fun _ => gg))
    (fun _ => (1 : Fin 2)) (P := W) pred
  obtain ⟨b,θ,ρ,hp,cp,run⟩ := q.binary_l
  have tr := ja_value_trans_l K lx
  have ff := ((pool f).mp fg).1
  have gf := ((pool g).mp gg).1
  obtain_dep ⟨r,rg,test⟩ := pool.amen_select_l Z hw oa lx src amen rx sub hp cp ρ (by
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

/-! ## 顺从结构上的 Σ₁ 代表长超幂

沿与原层相同的 j、κ、δ，重新证明换坐标和 Łoś 的所有库存义务。
新代表可以在 X 外，故此处不声称常值图共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ j R α X c E η L P B τ₀ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在投影之下直接用主结构的程序代表。排序参数 R ∈ X；
谓词 P 只须有截面且在 K 中，绝不要求 P ∈ X 或 P = R。 -/
theoremₛ Ra_pr1_d.amen_extender_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
    (src : Spred_d I c X P E) (amen : Ra_closed_d P X) (rx : M.mem R X)
    (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η L)
    (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X τ₀) (kp : M.mem κ τ₀)
    (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L) (lim : M.IsLimitOrdinal κ)
    (s : Dj_frame_d k κ L δ B j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) :
    ∃ G T F m, Dj_sigma_pool_d k ω κ c X G ∧ Dj_real_d k κ L δ δ B j X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m := by
  have kx := inc κ (ja_value_ordinals_l K le.1 ll κ ke)
  have tr := ja_value_trans_l K lx
  have sub : M.MemberSubset κ X := tr _ kx
  obtain_dep ⟨G,pool⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := X)
  obtain_dep ⟨T,F,col⟩ := wf.amen_raw_l C hw oa lx src amen cx cp kx pool
  have real : Dj_real_d k κ L δ δ B j X G T F :=
    ⟨pool.amen_extender_l Z hw oa lx src amen ke le ll inc proj kp old lim s kd,
      pool.amen_reindex_l Z hw oa lx src amen rx sub inc,
      pool.amen_distinguish_l Z hw oa lx src amen rx sub,col⟩
  have choice := pool.amen_choice_l Z hw oa lx src amen rx ke le ll inc proj kp old
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xh =>
    pool.amen_constant_l Z hw oa lx src amen rx sub xh)
  exact ⟨G,T,F,m,pool,real,choice,main,tr,real.trans_l Z,main.1,real.principal_delta_l Z main choice⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 顺从程序层的低部图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G L δ j A T F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (s : Dj_real_d k κ L δ δ A j X G T F)
  (main : Dj_principal_d κ δ X G T F m) (choice : Dj_choice_d κ L G)
include s main choice

theoremₛ Dj_real_d.amen_code_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d R α X) (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X) (rx : M.mem R X)
    (pool : Dj_sigma_pool_d k ω κ c X G) (kx : M.mem κ X)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) :
    Dj_frame_d k κ X δ T m ∧
      (∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      ∃ g, M.mem g G ∧ ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K lx) _ kx
  have witness : ∃ H, M.mem H G ∧ ∀ i a, Rd_entry_d i a H → i = a := by
    let p : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
    have d : p.IsDelta0 := .atom ..
    have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    obtain_dep ⟨H,hg,res⟩ := pool.amen_witness_l Z hw oa lx src amen rx ((ja_value_trans_l K lx) _ kx) (P := fun i a => i.val = a.val)
      ((dj_amen_pure_l Z lx src d cp).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
      (fun i _ => ⟨i,rfl⟩)
    refine ⟨H,hg,fun i a ia => ?_⟩
    have bh := ((pool _).mp hg).1.bound_l ia
    exact res ⟨i,sub _ bh.1⟩ ⟨a,bh.2⟩ ia
  obtain_dep ⟨g,gg,id⟩ := witness
  obtain ⟨move,coords⟩ := s.id_value_l Z main gg id choice kx ok od
  have frame : Dj_frame_d k κ X δ T m :=
    ⟨move,s.principal_inj_l Z main,(ja_value_closed_l K oa lx).1,
      fun d c => s.principal_delta_l Z main choice d c,fun _ h => ja_separation_l Z oa lx h,
      fun φ ρ => ja_uniform_l Z oa lx kx kx φ ρ⟩
  refine ⟨frame,?_,g,gg,coords⟩
  intro u v ux b uv
  rcases b with h | h
  · exact s.id_subset_l Z main choice gg id coords frame ux h uv
  exact s.id_relation_l Z main choice gg id coords frame ux h uv

end YesMetaZFC.SetTheory.InnerModel
