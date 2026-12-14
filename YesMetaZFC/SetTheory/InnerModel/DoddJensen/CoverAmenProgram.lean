import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenRecord
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaProgram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaLibrary

/-! # 双谓词规范选值的统一 Σ₁ 式

在 `(C,B)` 上使用层的真正构造谓词 A 作为最后一个集合参数。
只要求 B 在层中各集合上的迹属于 C；不把 B 本身作为参数。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def dj_amen_plain_m : Formula 1 13 :=
  .conj (ra_cut_m (.bound 12) (.bound 3) (.bound 0))
    (.conj (ra_osc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
      (dj_amen_min_m (.bound 6) (.bound 4) (.bound 5) (.bound 8) (.bound 9)
        (.bound 10) (.bound 11) (.bound 7)))

private theoremₛ dj_amen_plain_closed_l : dj_amen_plain_m.FreeClosed :=
  ⟨ra_cut_m_freeClosed (.bound 12) (.bound 3) (.bound 0) rfl rfl rfl,
    ra_osc_m_freeClosed (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      rfl rfl rfl rfl rfl rfl,
    dj_amen_min_m_freeClosed (.bound 6) (.bound 4) (.bound 5) (.bound 8) (.bound 9)
      (.bound 10) (.bound 11) (.bound 7) rfl rfl rfl rfl rfl rfl rfl rfl⟩

private theoremₛ dj_amen_plain_delta_l : dj_amen_plain_m.IsDelta0 :=
  .conj (ra_cut_delta_l ..) (.conj (ra_osc_delta_l ..) (dj_amen_min_delta_l ..))

private noncomputable def dj_amen_body_m : Formula 1 13 :=
  .conj (pr_cut_m (.bound 4) (.bound 6)) (pr_base_m dj_amen_plain_m)

private theoremₛ dj_ac_conj_l {d} {φ ψ : Formula 1 d} (a : φ.FreeClosed) (b : ψ.FreeClosed) :
    (.conj φ ψ : Formula 1 d).FreeClosed := ⟨a,b⟩

private theoremₛ dj_amen_body_closed_l : dj_amen_body_m.FreeClosed :=
  dj_ac_conj_l (pr_cut_closed_l (.bound 4) (.bound 6) rfl rfl) (pr_base_closed_l dj_amen_plain_m dj_amen_plain_closed_l)

private theoremₛ dj_amen_body_delta_l : Pr_delta_d dj_amen_body_m :=
  .conj (.cut ..) (.pure dj_amen_plain_delta_l)

/-- 依次为 x、缺省值、内部码、槽号、赋值列和原层谓词 A。 -/
noncomputable def dj_amen_choice_m : Formula 1 6 := rt_exists_m 7 dj_amen_body_m

theoremₛ dj_amen_choice_closed_l : dj_amen_choice_m.FreeClosed :=
  (rt_exists_closed_l (d := 6) (n := 7) dj_amen_body_m).mpr dj_amen_body_closed_l

theoremₛ dj_amen_choice_sigma1_l : Pr_sigma1_d dj_amen_choice_m :=
  Pr_sigma1_d.rt_exists_l (d := 6) (n := 7) (Pr_sigma1_d.bounded dj_amen_body_delta_l)

set_option backward.isDefEq.respectTransparency false in
theoremₛ dj_amen_choice_read_l (Z : M.Models ZF) {A B C α β c R L}
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α C)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (amen : Ra_closed_d B C)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 6)
    (par : (ρ.bound 5).val = A) :
    Formula.satisfies ρ dj_amen_choice_m ↔ Ra_sw_val_d (ZF.modelsKP Z) B C L
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val := by
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lx
  let u := (ρ.bound 1).val
  let a := (ρ.bound 2).val
  let i := (ρ.bound 3).val
  let s := (ρ.bound 4).val
  let x := (ρ.bound 0).val
  have read : Formula.satisfies ρ dj_amen_choice_m ↔
      ∃ E S V T p b D : {y // M.mem y C},
        Ra_cut_d B V.val E.val ∧ Ra_cut_d A T.val D.val ∧
          Ra_osc_d D.val b.val p.val T.val V.val S.val ∧
          Dj_amen_min_d k E.val V.val S.val u a i s x := by
    subst A
    simp only [dj_amen_choice_m, rt_exists_m, dj_amen_body_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      pr_cut_term_sat_l _ k hs tr]
    refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
    apply and_congr_right
    intro _
    rw [pr_base_sat_l _ k hs tr _ _ dj_amen_plain_delta_l]
    simp only [dj_amen_plain_m,Formula.satisfies_conj_iff,ra_cut_sat_l,ra_osc_sat_l k,dj_amen_min_sat_l k,pr_eval_l]
    rfl
  rw [read,dj_amen_segment_l Z oa lx ob ord amen]
  constructor
  · rintro ⟨E,S,V,T,p,b,D,cut,trc,cert,ok⟩
    exact ⟨V,S,E,(ja_order_seg_cert_l Z oa lx V.property (B := A)
      (fun _ _ => Iff.rfl)).mp ⟨b,p,T,D,trc,cert⟩,cut,ok⟩
  · rintro ⟨V,S,E,seg,cut,ok⟩
    obtain ⟨b,p,T,D,trc,cert⟩ :=
      (ja_order_seg_cert_l Z oa lx V.property (B := A) (fun _ _ => Iff.rfl)).mpr seg
    exact ⟨E,S,V,T,p,b,D,cut,trc,cert,ok⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 顺从主码上的统一代表

程序库存沿用原定义；不添加外部选择、标准 ω、B∈X、Jα[B]=X。
只在选择时显式传入 Jα[A] 的 A，五槽读取则连 A∈X 也不用。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω R B α X c E : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 同一参数列把任意二元程序的非空纤维一致选成单元。
这里不要求程序在所有输入上有值。 -/
theoremₛ dj_amen_uniform_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (rx : M.mem R X) (src : Spred_d I c X B E) (amen : Ra_closed_d B X)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n) :
    ∃ ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 4, ∀ x : {v // M.mem v X},
      (∀ y, Formula.satisfies ((ρ.push x).push y) dj_amen_choice_m →
        Formula.satisfies ((ξ.push x).push y) φ) ∧
      ((∃ y, Formula.satisfies ((ξ.push x).push y) φ) →
        ∃ y, Formula.satisfies ((ρ.push x).push y) dj_amen_choice_m ∧
          ∀ z, Formula.satisfies ((ρ.push x).push z) dj_amen_choice_m → z = y) := by
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,run⟩ := dj_sigma_program_l Z hw src
    (ja_value_trans_l K lx) hp cp ξ
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  let ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 4 :=
    ⟨fun j => [⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩,⟨R,rx⟩].get j,fun _ => ⟨u,ux⟩⟩
  refine ⟨ρ,fun x => ?_⟩
  obtain_dep ⟨β,L,ob,ord⟩ := ja_order_rep_l Z oa lx
  have choose := dj_amen_value_l Z hw oa lx ob ord src amen ha x.property ax iw (s := s)
  have law y := (dj_amen_choice_read_l Z oa lx ob ord src amen ((ρ.push x).push y) rfl)
  refine ⟨fun y h => (run x y).mp (choose.1 y ((law y).mp h)), ?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,yes,un⟩ := choose.2 ⟨y,(run x y).mpr hy⟩
  exact ⟨z,(law z).mpr yes,fun w h => un w ((law w).mp h)⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 按统一真值程序构造顺从结构上的代表库存 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R B α X c E G f : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 每一个模型内部程序都有一个固定五槽的 Σ₁ 读式，包括非标准长度的程序。 -/
theoremₛ Dj_sigma_rep_d.amen_read_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X B E) (amen : Ra_closed_d B X)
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
    (dj_amen_read_l Z hw oa lx src amen ((ρ.push x).push y) ha iw).symm⟩

/-- 对每一个输入有输出的公式，都可由库存中的同一个代表作出选择。 -/
theoremₛ Dj_sigma_pool_d.amen_select_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X B E) (amen : Ra_closed_d B X) (rx : M.mem R X) (sub : M.MemberSubset κ X)
    (pool : Dj_sigma_pool_d k ω κ c X G)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n)
    (all : ∀ x : {v // M.mem v X}, M.mem x.val κ → ∃ y, Formula.satisfies ((ξ.push x).push y) φ) :
    ∃ g, M.mem g G ∧ ∀ x y : {v // M.mem v X}, Rd_entry_d x.val y.val g →
      Formula.satisfies ((ξ.push x).push y) φ := by
  obtain_dep ⟨ρ,choose⟩ := dj_amen_uniform_l Z hw oa lx rx src amen hp cp ξ
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,read⟩ := dj_sigma_program_l Z hw src
    (ja_value_trans_l K lx) dj_amen_choice_sigma1_l dj_amen_choice_closed_l ρ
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
