import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap

/-! # 整个相对层作值域的长超幂代表

固定 κ ∈ H = J_c[L]。代表为 H 中从 κ 到 H 的函数，不要求 H ∈ H，
也不把 H 外的所有 K 函数当作代表。逐个有限参数组在 H 中取传递界，
再把有界选择、矩阵和重标结果放回同一库存。c 可以是后继序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {κ H G X δ Y j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_pool_d
variable (p : Dj_pool_d H κ H G)
include p Z

theoremₛ self_constant_l {x} (xh : M.mem x H) :
    ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
  obtain_dep ⟨f,fh,fn,read⟩ := source_constant_l k (p.1.closed_l Z) p.1.1 xh
  exact ⟨f,(p.2 f).mpr ⟨fn,fh⟩,fun i ik => (read i x).mpr ⟨ik,rfl⟩⟩

/-- 任意有限组代表在同一传递小库存中；全层不必有统一的内部界。 -/
theoremₛ tile_l {n} (f : Fin n → M.Domain) (fg : ∀ i, M.mem (f i) G) :
    ∃ B P, M.mem B H ∧ M.TransitiveSet B ∧ M.mem κ B ∧
      Dj_pool_d H κ B P ∧ M.MemberSubset P G ∧ ∀ i, M.mem (f i) P := by
  obtain_dep ⟨_,_,oa,lev⟩ := p.1.2
  have fh i := ((p.2 _).mp (fg i)).2
  obtain_dep ⟨B,bh,tb,kb,_,inside⟩ := dj_coord_enclosure_l Z oa lev p.1.1 f fh
  obtain_dep ⟨P,pool⟩ := dj_pool_exists_l Z p.1 B
  refine ⟨B,P,bh,tb,kb,pool,?_,?_⟩
  · intro g gp
    obtain ⟨gn,gh⟩ := (pool.2 g).mp gp
    exact (p.2 g).mpr ⟨gn.mono_target_l ((p.1.trans_l Z) B bh),gh⟩
  intro i
  have fn := ((p.2 _).mp (fg i)).1
  exact (pool.2 _).mpr ⟨fn.retarget_l (fun u v => inside u v i),fh i⟩

/-- 分离和逐项选择都用 H 自己的有界真值，只有指标集须进入 X。 -/
theoremₛ self_choice_l
    (low : ∀ ⦃x⦄, M.mem x H → M.MemberSubset x κ → M.mem x X) :
    Dj_choice_d κ X G := by
  obtain_dep ⟨_,_,oa,lev⟩ := p.1.2
  constructor
  · intro n f fg φ d c
    obtain_dep ⟨S,sh,cut⟩ := dj_trace_l Z oa lev p.1.1 f
      (fun i => ((p.2 _).mp (fg i)).2) φ d c
    exact ⟨S,low sh (fun i hi => ((cut i).mp hi).1),cut⟩
  intro n f fg t ht φ d c
  have fh i := ((p.2 _).mp (fg i)).2
  obtain_dep ⟨S,sh,cut⟩ := dj_trace_l Z oa lev p.1.1 f fh _
    (.existsMem t d) ((Formula.existsMem_freeClosed ..).mpr ⟨ht,c⟩)
  obtain_dep ⟨g,gh,gn,select⟩ := dj_choose_witness_l Z oa lev p.1.1 sh
    (fun i hi => ((cut i).mp hi).1) f fh t ht φ d c (fun i hi => ((cut i).mp hi).2)
  exact ⟨g,(p.2 g).mpr ⟨gn,gh⟩,fun i ik h => select i ((cut i).mpr ⟨ik,h⟩)⟩

/-- 两个不同值的区别由一个共同内部传递界中的元素见证。 -/
theoremₛ self_distinguish_l : Dj_distinguish_d G := by
  intro f g fg gg
  let u : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  obtain_dep ⟨B,P,bh,tb,kb,q,_,inP⟩ := p.tile_l Z u (Fin.cases fg (fun _ => gg))
  obtain_dep ⟨b,bg,cb⟩ := p.self_constant_l Z bh
  let h : Fin 3 → M.Domain := Fin.cases b u
  have hg : ∀ i, M.mem (h i) G := Fin.cases bg (Fin.cases fg (fun _ => gg))
  have fn i := ((p.2 _).mp (hg i)).1
  let φ : Formula 1 4 := .imp (.iff (.mem .newest (.bound 2)) (.mem .newest (.bound 3)))
    (Formula.extensionalEq (.bound 2) (.bound 3))
  have read (ρ : Env M 4) : Formula.satisfies ρ φ ↔
      ((M.mem (ρ.bound 0) (ρ.bound 2) ↔ M.mem (ρ.bound 0) (ρ.bound 3)) → ρ.bound 2 = ρ.bound 3) := by
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have d : φ.IsDelta0 := .imp (.iff (.mem ..) (.mem ..)) (.atom ..)
  have c : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  have choice : Dj_choice_d κ H G := p.self_choice_l Z (fun _ hh _ => hh)
  obtain_dep ⟨r,rg,sel⟩ := choice.select h hg (.bound 0) rfl d c
  refine ⟨r,rg,?_⟩
  intro i x y z ix iy iz
  have ik := (fn 1).bound_l ix |>.1
  let w : Fin 3 → M.Domain := Fin.cases B (Fin.cases x (fun _ => y))
  have row : ∀ t, Rd_entry_d i (w t) (h t) := Fin.cases (cb i ik) (Fin.cases ix (fun _ => iy))
  have ex : Dj_point_d h (.existsMem (.bound 0) φ) i := by
    refine ⟨w,row,(Formula.satisfies_existsMem_iff ..).mpr ?_⟩
    have xb := (((q.2 _).mp (inP 0)).1.bound_l ix).2
    have yb := (((q.2 _).mp (inP 1)).1.bound_l iy).2
    by_cases eq : x = y
    · exact ⟨κ,kb,(read _).mpr (fun _ => eq)⟩
    apply Classical.byContradiction
    intro none
    have same t (ht : M.mem t B) : M.mem t x ↔ M.mem t y :=
      Classical.byContradiction fun bad => none ⟨t,ht,(read _).mpr (fun e => (bad e).elim)⟩
    exact eq (Z.1.eq_of_same_members x y fun t =>
      ⟨fun tx => (same t (tb x xb t tx)).mp tx,fun ty => (same t (tb y yb t ty)).mpr ty⟩)
  have vals : ∀ l, Rd_entry_d i (Fin.cases z w l) (Fin.cases r h l) := Fin.cases iz row
  have all : ∀ l, Fn0_d κ H (Fin.cases r h l) := Fin.cases ((p.2 _).mp rg).1 fn
  have sat := (dj_point_env_l all ik _ vals _).mp (sel i ik ex)
  exact (read _).mp ((Formula.satisfies_conj_iff ..).mp sat).2

/-- 任意两代表的相等矩阵和成员矩阵都由 κ² 旧码支付。 -/
theoremₛ self_ext_l (s : Dj_frame_d k κ X δ Y j)
    (joint : Dj_directed_d κ δ j) (kd : M.mem κ δ)
    (low : ∀ ⦃R⦄, M.mem R H → Ra_bounded_d κ R → M.mem R X) :
    Dj_ext_d k κ X δ δ Y j H G := by
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have qh := p.1.product_l Z p.1.1 p.1.1 sq
  have full R (rq : M.MemberSubset R Q) (rh : M.mem R H) : M.mem R X :=
    low rh ((ra_bounded_iff_l sq).mpr (.inr rq))
  have row f g (fg : M.mem f G) (gg : M.mem g G) :
      Dj_matrix_in_d κ X (Dj_apply_d f g Eq) ∧ Dj_matrix_in_d κ X (Dj_apply_d f g M.mem) := by
    let u : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
    obtain_dep ⟨B,P,bh,_,_,q,_,hit⟩ := p.tile_l Z u (Fin.cases fg (fun _ => gg))
    have sm := (q.stock_l Z).extender_l Z s (fun _ h => h) ⟨κ,kd⟩ joint sq qh full bh (fun _ h => h)
    exact ⟨sm.equal f g (hit 0) (hit 1),sm.member f g (hit 0) (hit 1)⟩
  exact ⟨s,fun _ h => h,⟨κ,kd⟩,joint,fun f fg => ((p.2 f).mp fg).1,
    fun f g fg gg => (row f g fg gg).1,fun f g fg gg => (row f g fg gg).2⟩

/-- 反方向只需库存能读每个实际坐标投影，不需 X ⊆ H。 -/
theoremₛ self_project_l (back : ∀ r, M.mem r X → Fn0_d κ κ r → M.mem r H) :
    Dj_projectable_d κ X H G := by
  intro r f rx fr fg
  obtain_dep ⟨B,P,bh,_,_,q,sub,hit⟩ := p.tile_l Z (fun _ : Fin 1 => f) (fun _ => fg)
  obtain_dep ⟨g,gp,c⟩ := (q.stock_l Z).reindex_l Z bh (fun _ h => h) back r f rx fr (hit 0)
  exact ⟨g,sub g gp,c.retarget_l ((p.2 f).mp fg).1⟩

end Dj_pool_d

end YesMetaZFC.SetTheory.InnerModel
