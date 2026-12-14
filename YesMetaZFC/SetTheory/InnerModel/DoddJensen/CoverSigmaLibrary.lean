import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaProgram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations

/-! # Σ₁ 代表的内部库存

代表不要求本身属于前驱层。程序和参数都由模型量化；
从任一代表按原生统一真值式读回图，反方向以内部程序作分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G f : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_sigma_rep_d / dj_sigma_rep_m (ω κ c X f) in M using (kp_pair_l k), k.1 :=
  ⟪∃ a n F r i b s, Ss1_formula_d(ω,a,n,F,r) ∧ i ∈ ω ∧ b ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s,b,X) ∧
    ∀ x ∈ κ, ∀ y ∈ X, rd_entry0_sat_l(x,y,f) ↔ Ssk_wit_d(ω,c,X,x,a,i,s,y)⟫

variable (k : M.Models KP) in
set_predicate Dj_sigma_pool_d / dj_sigma_pool_m (ω κ c X G) in M using k, k.1 :=
  ⟪∀ f, f ∈ G ↔ Fn0_d(κ,X,f) ∧ Dj_sigma_rep_d(ω,κ,c,X,f)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ dj_sigma_pool_l : ∃ G, Dj_sigma_pool_d k ω κ c X G := by
  obtainₛ S, space := ⟪κ ⟶ X⟫ using I
  obtainₛ G, sep := ⟪f ∈ S | Dj_sigma_rep_d(ω,κ,c,X,f)⟫ via Z
  exact ⟨G,fun f => (sep f).trans (and_congr
    ((space f).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)⟩

/-- 每一个模型内部程序都有一个固定五槽的 Σ₁ 读式，包括非标准长度的程序。 -/
theoremₛ Dj_sigma_rep_d.read_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E)
    (rep : Dj_sigma_rep_d k ω κ c X f) :
    ∃ ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 3,
      ∀ x y : {v // M.mem v X}, M.mem x.val κ →
        (Rd_entry_d x.val y.val f ↔ Formula.satisfies ((ρ.push x).push y) pr_swt_m) := by
  obtain_dep ⟨a,n,F,r,i,b,s,ha,iw,bw,fs,read⟩ := rep
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  let ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 3 :=
    ⟨fun j => [⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j,fun _ => ⟨u,ux⟩⟩
  exact ⟨ρ,fun x y hx => (read x.val hx y.val y.property).trans
    (pr_swt_read_l Z hw oa lx src (fun _ _ => Iff.rfl) ((ρ.push x).push y) ha iw).symm⟩

/-- 对每一个输入有输出的公式，都可由库存中的同一个代表作出选择。 -/
theoremₛ Dj_sigma_pool_d.select_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E) (sub : M.MemberSubset κ X)
    (pool : Dj_sigma_pool_d k ω κ c X G)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n)
    (all : ∀ x : {v // M.mem v X}, M.mem x.val κ → ∃ y, Formula.satisfies ((ξ.push x).push y) φ) :
    ∃ g, M.mem g G ∧ ∀ x y : {v // M.mem v X}, Rd_entry_d x.val y.val g →
      Formula.satisfies ((ξ.push x).push y) φ := by
  obtain_dep ⟨ρ,choose⟩ := dj_sigma_uniform_l Z hw oa lx src hp cp ξ
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,read⟩ := dj_sigma_program_l Z hw src
    (ja_value_trans_l K lx) pr_skw_sigma1_l pr_skw_closed_l ρ
  obtain_dep ⟨Q,sq⟩ := KP.kprod_exists_l k κ X
  obtainₛ g, sep := ⟪p ∈ Q | ∃ x ∈ κ, ∃ y ∈ X,
    kpair0_sat_l(p,x,y) ∧ Ssk_wit_d(ω,c,X,x,a,i,s,y)⟫ via Z
  have code x (hx : M.mem x κ) y (hy : M.mem y X) :
      Rd_entry_d x y g ↔ Ssk_wit_d I ω c X x a i s y := by
    constructor
    · rintro ⟨p,pair,pg⟩
      obtain_dep ⟨x',_,y',_,tag,h⟩ := ((sep p).mp pg).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact h
    · intro h
      obtain_dep ⟨p,tag⟩ := I.total x y
      exact ⟨p,tag,(sep p).mpr ⟨(sq p).mpr ⟨x,hx,y,hy,tag⟩,x,hx,y,hy,tag,h⟩⟩
  have test (x y : {v // M.mem v X}) (hx : M.mem x.val κ) :=
    (code x.val hx y.val y.property).trans (read x y)
  have fn : Fn0_d κ X g := by
    refine ⟨fun p pg => (sq p).mp ((sep p).mp pg).1,?_,?_⟩
    · intro x hx
      let v : {t // M.mem t X} := ⟨x,sub x hx⟩
      obtain_dep ⟨y,yes,_⟩ := (choose v).2 (all v hx)
      exact ⟨y.val,y.property,(test v y hx).mpr yes⟩
    · intro x hx y hy z hz xy xz
      let v : {t // M.mem t X} := ⟨x,sub x hx⟩
      obtain_dep ⟨_,_,unique⟩ := (choose v).2 (all v hx)
      exact congrArg Subtype.val ((unique ⟨y,hy⟩ ((test v _ hx).mp xy)).trans
        (unique ⟨z,hz⟩ ((test v _ hx).mp xz)).symm)
  exact ⟨g,(pool g).mpr ⟨fn,a,l,F,r,i,b,s,ha,iw,bw,fs,code⟩,
    fun x y xy => (choose x).1 y ((test x y (fn.bound_l xy).1).mp xy)⟩

end YesMetaZFC.SetTheory.InnerModel
