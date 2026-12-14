import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveClub

/-! # 从原子谓词测试构造目标真颜色

正代表存在性是背景语言中的分离式。两个代表可以处在不同坐标；
用同一坍塌图给出的二元相等关系在共同坐标排除正、负相撞。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ δ X Y j A G T F m U V C d c R : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_active_mark_d / dj_active_mark_m (δ j G F U t) in M using e :=
  ⟪∃ f ∈ G, ∃ ξ ∈ δ, Dj_realize_d(F,f,ξ,t) ∧ ∃ a b, rd_entry0_sat_l(a,b,j) ∧ ξ ∈ b ∧
    ∀ i ∈ a, ∀ x, rd_entry0_sat_l(i,x,f) → x ∈ U⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (real : Dj_real_d k κ X δ δ Y j A G T F)
variable {src : Spred_d I c A U R}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
include Z real

namespace Dj_real_d

private theoremₛ active_collision_l {x y : Dj_term_m G δ} {t}
    (xt : x.value F t) (yt : y.value F t)
    (yes : Dj_at_seed_d j x.pt (fun i => ∀ u, Rd_entry_d i u x.fn → M.mem u U))
    (no : Dj_at_seed_d j y.pt (fun i => ∀ u, Rd_entry_d i u y.fn → ¬ M.mem u U)) :
    False := by
  obtain_dep ⟨ξ,p,q,zd,xp,yq⟩ := real.joint x.index y.index
  have eq := (real.eq_l Z xt yt).mp rfl
  obtain_dep ⟨i,⟨⟨a,ia,hit⟩,b,ib,miss⟩,a',b',ia',ib',u,v,au,bv,rfl⟩ :=
    real.realize_l Z (real.inter_l Z (real.pull_l Z zd xp yes) (real.pull_l Z zd yq no))
      (real.pull_two_l Z zd xp yq eq)
  have ea := (fn0_function_l k xp.1).1.2 i a a' ia ia'
  have eb := (fn0_function_l k yq.1).1.2 i b b' ib ib'
  exact miss u (eb.symm ▸ bv) (hit u (ea.symm ▸ au))

theoremₛ active_color_l (trace : Dj_table_trace_d k src κ X G) :
    ∃ V, M.MemberSubset V T ∧ Dj_table_color_d δ j G F U V := by
  obtainₛ V, read := ⟪t ∈ T | Dj_active_mark_d(δ,j,G,F,U,t)⟫
  refine ⟨V,fun _ h => ((read _).mp h).1,?_⟩
  intro h hg ξ xd t ht
  let y : Dj_term_m G δ := ⟨h,ξ,hg,xd⟩
  have yt : y.value F t := ht
  obtain_dep ⟨J,jx,jk,ev⟩ := trace (fun _ : Fin 1 => h) (fun _ => hg)
    (.bounded (.predicate .newest)) ⟨rfl,rfl⟩
  have cut i : M.mem i J ↔ M.mem i κ ∧ M.mem i J := ⟨fun u => ⟨jk _ u,u⟩,And.right⟩
  have test i (ik : M.mem i κ) u (iu : Rd_entry_d i u h) : M.mem i J ↔ M.mem u U := by
    let a : N.Domain := ⟨u,((real.functions _ hg).bound_l iu).2⟩
    let η : Env N 1 := ⟨fun _ => a,fun _ => a⟩
    exact (ev i ik η (fun _ => iu)).trans ((Formula.satisfies_mem_iff ..).trans
      (spred_read_l I k src a.val a.val).1)
  rcases real.dichotomy_l Z xd jx cut with yes | no
  · have pos : Dj_at_seed_d j ξ (fun i => ∀ u, Rd_entry_d i u h → M.mem u U) :=
      yes.mono_l fun i ij u iu => (test i (jk _ ij) u iu).mp ij
    obtain_dep ⟨a,b,ab,xb,mark⟩ := pos
    have tv : M.mem t V := (read t).mpr ⟨real.bound_l Z yt,h,hg,ξ,xd,ht,a,b,ab,xb,mark⟩
    exact ⟨a,b,ab,xb,fun i ia u iu => iff_of_true (mark i ia u iu) tv⟩
  · have neg : Dj_at_seed_d j ξ (fun i => ∀ u, Rd_entry_d i u h → ¬ M.mem u U) :=
      (real.inter_l Z (real.principal_l Z xd) no).mono_l
        fun i z u iu p => z.2 ((test i z.1 u iu).mpr p)
    have nv : ¬ M.mem t V := by
      intro tv
      obtain_dep ⟨_,f,fg,ζ,zd,ft,pos⟩ := (read t).mp tv
      exact real.active_collision_l Z (U := U) (x := ⟨f,ζ,fg,zd⟩) ft yt pos neg
    exact neg.mono_l (Q := fun i => ∀ u, Rd_entry_d i u h → (M.mem u U ↔ M.mem t V))
      fun _ miss u iu => iff_of_false (miss u iu) nv

end Dj_real_d

variable (Z₀ : M.Models ZFC)
local_alias "W" => ZFC.models_zf_l Z₀
local_alias "p" => ZF.modelsKP W
omit Z real in
/-- 同时构造测度的目标解释及它的实际 ω-交；此处尚未断言目标正规。 -/
theoremₛ Dj_real_d.active_target_l (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal (kp_pair_l p) δ) (kd : M.mem κ δ)
    (club : Oc_club_filter_d δ C) (positive : M.MemberSubset U C)
    {hs : Spred_d (kp_pair_l p) c A U R}
    (h : Dj_real_d p κ X δ δ Y j A G T F)
    (main : Dj_principal_d κ δ A G T F m) (s : Dj_bounded_map_d A T m)
    (dd : Rd_entry_d δ d m) (trace : Dj_table_trace_d p hs κ X G) :
    ∃ V, M.MemberSubset V T ∧ Dj_table_color_d δ j G F U V ∧ Dj_cc_d ω d V := by
  obtain_dep ⟨V,vt,color⟩ := h.active_color_l W (src := hs) trace
  exact ⟨V,vt,color,h.active_cc_l Z₀ hw wd reg kd club main color positive vt s dd⟩

end YesMetaZFC.SetTheory.InnerModel
