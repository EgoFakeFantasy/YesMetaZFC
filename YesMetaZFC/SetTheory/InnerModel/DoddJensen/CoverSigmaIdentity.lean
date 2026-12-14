import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaLevel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirAgreement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaRelation

/-! # 只用恒等代表恢复临界点像

此处不能假定扩大后的库存对任意背景分离封闭。利用相等性矩阵本身
代替 ExtenderOrdinals 中用分离得到的函数截取；以常值 κ 的坍塌值为
目标，直接构造内部序同构。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L δ j A T F m H : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_sigma_pool_d.id_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
    (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X) :
    ∃ H, M.mem H G ∧ ∀ i a, Rd_entry_d i a H → i = a := by
  let p : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
  have d : p.IsDelta0 := .atom ..
  have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  obtain_dep ⟨H,hg,res⟩ := pool.witness_l Z hw oa lx src sub (P := fun i a => i.val = a.val)
    ((dj_sigma_pure_l Z lx src d cp).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    (fun i _ => ⟨i,rfl⟩)
  refine ⟨H,hg,fun i a ia => ?_⟩
  have bh := ((pool _).mp hg).1.bound_l ia
  exact res ⟨i,sub _ bh.1⟩ ⟨a,bh.2⟩ ia

variable (s : Dj_real_d k κ L δ δ A j X G T F)
  (main : Dj_principal_d κ δ X G T F m)
  (hg : M.mem H G) (id : ∀ i a, Rd_entry_d i a H → i = a)
include s main hg id

/-- 每个常值 κ 下的元素命中恒等代表的一列。 -/
theoremₛ Dj_real_d.id_onto_l {v u} (kv : Rd_entry_d κ v m) (uv : M.mem u v) :
    ∃ ξ, M.mem ξ δ ∧ Dj_realize_d F H ξ u := by
  obtain_dep ⟨_,h,hh,con,η,yd,yv⟩ := (main.2 κ v).mp kv
  let y : Dj_term_m G δ := ⟨h,η,hh,yd⟩
  obtain_dep ⟨x,xu⟩ := s.onto_l Z (s.trans_l Z _ (main.1.bound_l kv).2 _ uv)
  obtain_dep ⟨D,dl,graph⟩ := s.equal _ _ x.member hg
  obtain_dep ⟨J,_,dj⟩ := s.inject.1.2.2 _ dl
  obtain_dep ⟨B,W,bw,xy,test⟩ := (s.member_l Z xu (y := y) yv).mp uv
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
      (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 5)))))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ i, M.mem i a → ∀ l, M.mem l a → Rd_entry_d i l b → ∃ z, M.mem z a ∧ Rd_entry_d i z c := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have pos := (read κ B D).mpr (by
    intro i ik l lk il
    obtain_dep ⟨a,b,ia,lb,ab⟩ := test i ik l lk il
    have ak : M.mem a κ := (fn0_function_l k (s.functions _ hh)).1.2 l b κ lb (con l lk) ▸ ab
    obtain_dep ⟨q,_,aq⟩ := (s.functions _ hg).2.1 a ak
    exact ⟨a,ak,(graph i ik a ak).mpr ⟨a,q,ia,aq,id a q aq⟩⟩)
  have abs := s.delta (p := φ) (.forallMem _ (.forallMem _ (.imp
    (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ B D) (ρ δ W J)
    (Fin.cases s.move (Fin.cases bw (fun _ => dj)))
  obtain_dep ⟨ξ,xd,hit⟩ := (read δ W J).mp (abs.mp pos) x.pt x.index η yd xy
  let z : Dj_term_m G δ := ⟨H,ξ,hg,xd⟩
  obtain_dep ⟨w,_,zw⟩ := s.value_l Z z
  have same : x.test z κ j Eq := (s.read_l Z x.index xd dj graph).mpr hit
  exact ⟨ξ,xd,((s.eq_l Z xu zw).mpr same).symm ▸ zw⟩

/-- 不预设坐标已被正确坍塌，也不预设 κ 的像。 -/
theoremₛ Dj_real_d.id_value_l (choice : Dj_choice_d κ L G)
    (kx : M.mem κ X) (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) :
    Rd_entry_d κ δ m ∧ ∀ ξ, M.mem ξ δ → Dj_realize_d F H ξ ξ := by
  obtain_dep ⟨v,_,kv⟩ := main.1.2.1 κ kx
  obtain_dep ⟨_,h,hh,con,_⟩ := (main.2 κ v).mp kv
  have low {i u} (hi : M.mem i δ) (hu : Dj_realize_d F H i u) : M.mem u v := by
    let p : Formula 1 2 := .mem .newest (.bound 1)
    let ρ : Env M 2 := ⟨Fin.cases u (fun _ => v),fun _ => v⟩
    have hit := s.los_l Z choice (φ := p) (.mem ..) ⟨rfl,rfl⟩ i hi
      (Fin.cases H (fun _ => h)) (Fin.cases hg (fun _ => hh)) ρ
      (Fin.cases hu (fun _ => s.const_at_l Z main hi hh con kv))
    obtain_dep ⟨a,ak,read⟩ := s.realize_l Z (s.principal_l Z hi) hit
    obtain_dep ⟨b,_,ab⟩ := (s.functions _ hg).2.1 a ak
    exact (read (Fin.cases b (fun _ => κ)) (Fin.cases ab (fun _ => con a ak))).mp
      (id a b ab ▸ ak : M.mem b κ)
  obtainₛ g, fn, spec := ⟪i ∈ δ ↦ x ∈ v | Dj_realize_d(F, H, i, x)⟫ using I
  case total => exact fun i hi => (s.value_l Z ⟨H,i,hg,hi⟩).imp fun _ h => h.2
  case unique =>
    intro i hi x y hx hy
    let t : Dj_term_m G δ := ⟨H,i,hg,hi⟩
    exact (s.eq_l Z (x := t) (y := t) hx hy).mpr (s.refl_l Z t)
  have tr : M.TransitiveSet v := by
    let p := Formula.isTransitive (.newest : Term 1)
    have keep := s.principal_delta_l Z main choice (φ := p) (Formula.isTransitive_delta0 _)
      (by simp -implicitDefEqProofs [p]) ⟨fun _ => κ,fun _ => κ⟩ ⟨fun _ => v,fun _ => v⟩ (fun _ => kv)
    exact (Formula.satisfies_isTransitive_iff ..).mp
      (keep.mp ((Formula.satisfies_isTransitive_iff ..).mpr ok.transitive))
  have col : Mc_map_d δ v g := by
    refine ⟨fn0_of_function_l k fn, fun u uv => ?_, ?_⟩
    · obtain_dep ⟨i,hi,hu⟩ := s.id_onto_l Z main hg id kv uv
      exact ⟨i,(spec i u).mpr ⟨hi,hu⟩⟩
    intro i l a b ia lb
    obtain ⟨hi,ha⟩ := (spec i a).mp ia
    obtain ⟨hl,hb⟩ := (spec l b).mp lb
    exact (s.id_order_l Z hg id hi hl ha hb).symm
  have same i a (ia : Rd_entry_d i a g) : i = a :=
    mc_fixed_transitive_l K od.transitive (fun _ h => h) (fn.input_mem_of_pairMember ia)
      (col.canonical_l K tr ia)
  have eq : δ = v := by
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro hi
      obtain_dep ⟨a,av,ia⟩ := fn.2.2 i hi
      exact (same i a ia).symm ▸ av
    · intro iv
      obtain_dep ⟨a,ai⟩ := col.onto i iv
      exact same a i ai ▸ fn.input_mem_of_pairMember ai
  refine ⟨eq.symm ▸ kv,fun ξ xd => ?_⟩
  obtain_dep ⟨a,_,ia⟩ := fn.2.2 ξ xd
  exact ((spec ξ ξ).mp ((same ξ a ia).symm ▸ ia)).2

end YesMetaZFC.SetTheory.InnerModel

/-! ## 扩大代表库后的双坐标同步

只用已构成的恒等代表。常值图的值与原有界图吻合的依据是实际矩阵与
一个共同投影上的三槽测试，而不是假定常值图与原图在整个源上相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ g X G L δ A j T F m : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (s : Dj_real_d k κ L δ δ A j X G T F)
  (main : Dj_principal_d κ δ X G T F m) (choice : Dj_choice_d κ L G)
  (gg : M.mem g G) (id : ∀ i a, Rd_entry_d i a g → i = a)
  (coords : ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ)
include s main choice gg id coords

/-- 逐个原坐标解码一张带参数的有界测试表。 -/
theoremₛ Dj_real_d.id_matrix_l {R S U V ξ η} (rs : Rd_entry_d R S j)
    (uv : Rd_entry_d U V m) {φ : Formula 1 3} (d : φ.IsDelta0) (cφ : φ.FreeClosed)
    (law : ∀ i, M.mem i κ → ∀ t, M.mem t κ →
      (Rd_entry_d i t R ↔ Formula.satisfies
        (⟨Fin.cases i (Fin.cases t (fun _ => U)),fun _ => i⟩ : Env M 3) φ))
    (xd : M.mem ξ δ) (yd : M.mem η δ) :
    Rd_entry_d ξ η S ↔ Formula.satisfies
      (⟨Fin.cases ξ (Fin.cases η (fun _ => V)),fun _ => ξ⟩ : Env M 3) φ := by
  let P (a b : M.Domain) := Formula.satisfies
    (⟨Fin.cases a (Fin.cases b (fun _ => U)),fun _ => a⟩ : Env M 3) φ
  let x : Dj_term_m G δ := ⟨g,ξ,gg,xd⟩
  let y : Dj_term_m G δ := ⟨g,η,gg,yd⟩
  have fg := s.functions _ gg
  have read i (ik : M.mem i κ) t (tk : M.mem t κ) : Rd_entry_d i t R ↔ Dj_apply_d g g P i t := by
    refine (law i ik t tk).trans ?_
    obtain_dep ⟨a,_,ia⟩ := fg.2.1 i ik
    obtain_dep ⟨b,_,tb⟩ := fg.2.1 t tk
    exact (dj_apply_iff_l fg fg ((id i a ia).symm ▸ ia : Rd_entry_d i i g)
      ((id t b tb).symm ▸ tb : Rd_entry_d t t g) P).symm
  have mat : Dj_matrix_in_d κ L (Dj_apply_d g g P) :=
    ⟨R,s.inject.1.input_mem_of_pairMember rs,read⟩
  have eq : x.test y κ j P ↔ Rd_entry_d ξ η S := s.read_l Z xd yd rs read
  obtain_dep ⟨ζ,p,q,zd,xp,yq⟩ := s.joint xd yd
  obtain_dep ⟨a,ag,cp,ax⟩ := s.reindex_l Z zd xd xp gg (coords ξ xd)
  obtain_dep ⟨b,bg,cq,by'⟩ := s.reindex_l Z zd yd yq gg (coords η yd)
  have hit := s.truth_l Z (x := x) (y := y) zd xp yq mat cp cq
  obtain_dep ⟨_,c,cg,con,_⟩ := (main.2 U V).mp uv
  have cv := s.const_at_l Z main zd cg con uv
  let ρ : Env M 3 := ⟨Fin.cases ξ (Fin.cases η (fun _ => V)),fun _ => ξ⟩
  let f : Fin 3 → M.Domain := Fin.cases a (Fin.cases b (fun _ => c))
  have hd := s.los_l Z choice (φ := φ) d cφ ζ zd f (Fin.cases ag (Fin.cases bg (fun _ => cg))) ρ
    (Fin.cases ax (Fin.cases by' (fun _ => cv)))
  obtain_dep ⟨i,ik,yes,sat⟩ := s.realize_l Z (s.principal_l Z zd) (s.inter_l Z hit hd)
  obtain_dep ⟨u,_,iu⟩ := (s.functions _ ag).2.1 i ik
  obtain_dep ⟨v,_,iv⟩ := (s.functions _ bg).2.1 i ik
  have step := sat (Fin.cases u (Fin.cases v (fun _ => U)))
    (Fin.cases iu (Fin.cases iv (fun _ => con i ik)))
  refine eq.symm.trans ((yes u v iu iv).symm.trans (Iff.trans ?_ step))
  exact Formula.closed_env_l φ cφ rfl

/-- 原κ²码在两图中作同一解释。 -/
theoremₛ Dj_real_d.id_relation_l (frame : Dj_frame_d k κ X δ T m) {R S}
    (rh : M.mem R X)
    (bound : ∀ p, M.mem p R → ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M p i t)
    (rs : Rd_entry_d R S j) : Rd_entry_d R S m := by
  obtain_dep ⟨V,_,rv⟩ := main.1.2.1 R rh
  have left := s.square_bound_l Z rs bound
  have right := frame.square_bound_l Z rv bound
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have test (a b c : M.Domain) : Formula.satisfies
      (⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩ : Env M 3) φ ↔ Rd_entry_d a b c := by
    simp only [φ,rd_entry0_sat_l Z.1]
    rfl
  have eq i t (hi : M.mem i δ) (ht : M.mem t δ) : Rd_entry_d i t S ↔ Rd_entry_d i t V :=
    (s.id_matrix_l Z main choice gg id coords rs rv (φ := φ)
      (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [φ])
      (fun a _ b _ => (test a b R).symm) hi ht).trans (test i t V)
  suffices V = S by exact this ▸ rv
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pv
    obtain_dep ⟨i,hi,t,ht,tag⟩ := right p pv
    obtain_dep ⟨q,pair,qs⟩ := (eq i t hi ht).mpr ⟨p,tag,pv⟩
    exact I.unique pair tag ▸ qs
  · intro ps
    obtain_dep ⟨i,hi,t,ht,tag⟩ := left p ps
    obtain_dep ⟨q,pair,qv⟩ := (eq i t hi ht).mp ⟨p,tag,ps⟩
    exact I.unique pair tag ▸ qv

end YesMetaZFC.SetTheory.InnerModel

/-! ## Σ₁ 代表扩层后两个映射在所有 κ 小码上一致

先用恒等代表恢复 m(κ) = δ；然后比较原图与 m 在方块上的值。
对一元关系用其笛卡尔方块的对角，而非只在 j 的旧坐标上检验。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L δ j A T F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ dj_sigma_subset_l {u v} (s : Dj_frame_d k κ L δ A j)
    (h : M.MemberSubset u κ) (ab : Rd_entry_d u v j) : M.MemberSubset v δ := by
  have law := s.delta (p := Formula.subset (.newest : Term 2) (.bound 1))
    (.atom ..) (by simp -implicitDefEqProofs)
    ⟨Fin.cases u (fun _ => κ),fun _ => u⟩ ⟨Fin.cases v (fun _ => δ),fun _ => v⟩
    (Fin.cases ab (fun _ => s.move))
  simp only [Formula.satisfies_subset_iff] at law
  exact law.mp h

variable (s : Dj_real_d k κ L δ δ A j X G T F)
  (main : Dj_principal_d κ δ X G T F m) (choice : Dj_choice_d κ L G)
include s main choice

theoremₛ Dj_real_d.id_subset_l {g} (gg : M.mem g G) (id : ∀ i a, Rd_entry_d i a g → i = a)
    (coords : ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ)
    (frame : Dj_frame_d k κ X δ T m) {u v} (ux : M.mem u X)
    (uk : M.MemberSubset u κ) (uv : Rd_entry_d u v j) : Rd_entry_d u v m := by
  obtain_dep ⟨w,_,uw⟩ := main.1.2.1 u ux
  have vd := dj_sigma_subset_l Z s.toDj_frame_d uk uv
  have wd := dj_sigma_subset_l Z frame uk uw
  obtain_dep ⟨t,t',_,tt,pu,pv⟩ := s.slice_product_l Z uv
  have read {B D : M.Domain} (p : M.IsCartesianProduct I D B B) (i l : M.Domain) :
      Rd_entry_d i l D ↔ M.mem i B ∧ M.mem l B := by
    constructor
    · rintro ⟨z,tag,zd⟩
      obtain_dep ⟨_,ia,_,lb,pair⟩ := (p z).mp zd
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact ⟨ia,lb⟩
    · rintro ⟨ia,lb⟩
      obtain_dep ⟨z,pair⟩ := I.total i l
      exact ⟨z,pair,(p z).mpr ⟨i,ia,l,lb,pair⟩⟩
  let φ : Formula 1 3 := .conj (.mem .newest (.bound 2)) (.mem (.bound 1) (.bound 2))
  suffices v = w by exact this.symm ▸ uw
  apply Z.1.eq_of_same_members
  intro i
  by_cases hd : M.mem i δ
  · have law : M.mem i v ∧ M.mem i v ↔ M.mem i w ∧ M.mem i w :=
      (read pv i i).symm.trans (s.id_matrix_l Z main choice gg id coords tt uw
        (φ := φ) (.conj (.mem ..) (.mem ..)) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
        (fun i _ l _ => read pu i l) hd hd)
    simpa only [and_self] using law
  exact iff_of_false (fun h => hd (vd i h)) (fun h => hd (wd i h))

theoremₛ Dj_real_d.sigma_code_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d R α X) (src : Spred_d I c X R E)
    (pool : Dj_sigma_pool_d k ω κ c X G) (kx : M.mem κ X)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) :
    Dj_frame_d k κ X δ T m ∧
      (∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      ∃ g, M.mem g G ∧ ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ := by
  obtain_dep ⟨g,gg,id⟩ := pool.id_l Z hw oa lx src ((ja_value_trans_l K lx) _ kx)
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
