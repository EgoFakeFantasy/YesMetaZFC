import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveIterate

/-! # 与另一壳仅共享有界码的活跃谓词

另一壳不假定是同谓词的 Jensen 初段，源层高度也不必是极限。
由原层 κ 的实际编号、第一投影的分离及双坐标直接构造比较表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ α R X c E τ L G f g : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (kx : M.mem κ X)
  (proj : Ra_pr1_d k ω c X τ) (kp : M.mem κ τ)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

theoremₛ dj_active_function_l (p : M.Models KP) (fn : Fn0_d κ κ f) :
    Ra_bounded_d κ f := by
  have rel := fn0_function_l p fn
  right
  intro x xf
  obtain_dep ⟨i,j,ij⟩ := rel.1.1 x xf
  have h := fn.bound_l (a := i) (b := j) ⟨x,ij,xf⟩
  exact ⟨i,h.1,j,h.2,ij⟩

include hw oa lx src kx proj kp

theoremₛ Ra_pr1_d.active_index_l
    {t f} (tl : M.mem t X) (fl : M.mem f X) (inj : M.IsSetInjectionFromTo I f t κ)
    {P : B → Prop} (pred : Dj_query_d N (n := 1) (fun x => P (x 0))) :
    ∃ D, M.mem D X ∧ M.MemberSubset D t ∧
      ∀ x : B, M.mem x.val D ↔ M.mem x.val t ∧ P x := by
  have tr := ja_value_trans_l K lx
  let q := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have d : q.IsDelta0 := rd_entry0_delta_l ..
  have c : q.FreeClosed := by simp -implicitDefEqProofs [q]
  let σ : Fin 3 → Fin 2 ⊕ B := Fin.cases (.inl 0) (Fin.cases (.inl 1)
    (fun _ => .inr ⟨f,fl⟩))
  have test : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val f) :=
    ((dj_amen_pure_l Z lx src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  have pre : Dj_query_d N (n := 2) (fun x => P (x 0)) := pred.rename_l (fun _ => 0)
  have via : Dj_query_d N (n := 1) (fun x => ∃ y : B, Rd_entry_d y.val (x 0).val f ∧ P y) :=
    (test.conj_l pre).exists_l
  obtain ⟨n,ψ,ζ,hp,cp,run⟩ := via.unary_l
  obtain_dep ⟨C,cl,ck,testC⟩ := proj.amen_formula_l Z lx src hw kp (L := X) (fun _ hx _ => hx) hp cp ζ
  have read (i : B) (ik : M.mem i.val κ) := (testC i ik).trans (run i)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => f),fun _ => f⟩
  have law x : φ.denote ρ x ↔ ∃ i, M.mem i C ∧ Rd_entry_d x i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dl,cut⟩ := ja_separation_l Z oa lx tl φ ρ (Fin.cases cl (fun _ => fl))
  have sub : M.MemberSubset κ X := tr _ kx
  refine ⟨D,dl,fun x dx => ((cut x).mp dx).1,fun x =>
    (cut x.val).trans ((and_congr Iff.rfl (law x.val)).trans ?_)⟩
  constructor
  · rintro ⟨xt,i,ic,xi⟩
    obtain ⟨y,yi,py⟩ := (read ⟨i,sub _ (ck i ic)⟩ (ck i ic)).mp ic
    have eq : y = x := Subtype.ext (inj.2 _ _ _ yi xi)
    exact ⟨xt,eq ▸ py⟩
  · rintro ⟨xt,px⟩
    obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x.val xt
    exact ⟨xt,i,(read ⟨i,sub _ ik⟩ ik).mpr ⟨x,xi,px⟩,xi⟩

variable (lim : M.IsLimitOrdinal κ)
  (old : ∀ x, M.mem x X → Ra_bounded_d κ x → M.mem x L)
include lim old

/-- 活跃度数层上的矩阵本身先在源内生成；旧壳只需收进 κ² 的结果。 -/
theoremₛ Ra_pr1_d.active_matrix_l {P : B → B → Prop}
    (p : Dj_query_d N (n := 2) (fun x => P (x 1) (x 0))) :
    ∃ D, M.mem D L ∧ ∀ x y : B, M.mem x.val κ →
      M.mem y.val κ → (Rd_entry_d x.val y.val D ↔ P x y) := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.binary_l
  obtain ⟨ψ,hψ,cψ,pack⟩ := dj_sigma_pairs_l Z hp cp
  obtain_dep ⟨Q,i,qx,ix,sq,inj⟩ := ja_square_into_l Z hw oa lx lim kx
  let σ : Fin (d+1) → Fin 1 ⊕ B := Fin.cases (.inl 0) (fun r => .inr (ρ.bound r))
  have test : Dj_query_d N (n := 1) (fun x => Formula.satisfies (ρ.push (x 0)) ψ) :=
    ⟨d+1,ψ,σ,hψ,cψ,fun _ => Formula.closed_env_l _ cψ (funext (Fin.cases rfl (fun _ => rfl)))⟩
  obtain_dep ⟨D,dx,sub,law⟩ := proj.active_index_l Z hw oa lx src kx kp qx ix inj
    (P := fun x => Formula.satisfies (ρ.push x) ψ) test
  have tr := ja_value_trans_l K lx
  obtain ⟨_,yes⟩ := pack src tr (ja_value_closed_l K oa lx).1 ρ sq sub law
  have dl := old D dx ((ra_bounded_iff_l sq).mpr (.inr sub))
  exact ⟨D,dl,fun x y hx hy => (yes x y hx hy).trans (read x y)⟩

variable (pool : Dj_sigma_pool_d k ω κ c X G)
include pool
theoremₛ Dj_sigma_pool_d.active_compare_l (fg : M.mem f G) (gg : M.mem g G)
    (P : M.Domain → M.Domain → Prop)
    (p : Dj_query_d N (n := 2) (fun x => P (x 0).val (x 1).val)) :
    Dj_matrix_in_d κ L (Dj_apply_d f g P) := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K lx) κ
    kx
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  let a : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  let W := fun (_ : Fin 2 → B) (y : Fin 2 → B) => P (y 0).val (y 1).val
  obtain ⟨Q,q,read⟩ := pool.values_l Z hw oa lx src h
    (Fin.cases fg (fun _ => gg)) a (P := W) (p.rename_l (Fin.natAdd 2))
  obtain_dep ⟨D,dl,test⟩ := proj.active_matrix_l Z hw oa lx src kx kp lim old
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

theoremₛ Dj_sigma_pool_d.active_extender_l {δ j T}
    (s : Dj_frame_d k κ L δ T j) (kd : M.mem κ δ) :
    Dj_ext_d k κ L δ δ T j X G := by
  obtain_dep ⟨u,v,ux,vx,fu,fv,hit⟩ := ja_coordinates_l Z hw oa lx lim kx
  have ul := old u ux (dj_active_function_l k fu)
  have vl := old v vx (dj_active_function_l k fv)
  have joint : Dj_directed_d κ δ j := fun _ _ => s.combine_l Z ul vl fu fv hit
  refine ⟨s,fun _ h => h,⟨κ,kd⟩,joint,fun f fg => ((pool f).mp fg).1,
    fun f g fg gg => pool.active_compare_l Z hw oa lx src kx proj kp lim old fg gg Eq ?_,
    fun f g fg gg => pool.active_compare_l Z hw oa lx src kx proj kp lim old fg gg M.mem ?_⟩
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
