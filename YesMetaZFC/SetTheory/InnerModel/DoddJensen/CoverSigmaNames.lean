import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaLast

/-! # 第一投影恰在底层时的统一 Σ₁ 名字

名字是对象模型中内部有限的序数集，在同一低层上；每个原层元素都能取到
至少一个单值名字。不对无效码要求单值性，也不要求内部程序的长度外部标准。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R α X c E η κ L : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_pr1_d.floor_names_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E) (ex : M.mem η X)
    (ll : Ja_value_d R η L) (ke : M.mem κ η) (rel : M.IsSetRelationOn I R κ)
    (proj : Ra_pr1_d k ω c X η) :
    ∃ p, M.mem p X ∧ Ra_generated_d k ω R X η p ∧
      ∀ x, M.mem x X → ∃ P, M.mem P L ∧ Finite_d I ω P ∧ M.MemberSubset P η ∧
        ∀ ζ : Env (smdl_structure_l I (R := E) src.1.2.1) 3,
          (ζ.bound 1).val = P → (ζ.bound 2).val = p →
            (Formula.satisfies ζ pr_sp_name_m ↔ (ζ.bound 0).val = x) := by
  have tr := ja_value_trans_l K lx
  have sub := tr η ex
  have oe := proj.1
  have wk := ja_pr1_omega_l Z hw oa lx proj
  obtain_dep ⟨W,miss,query⟩ := proj.2.1
  obtain_dep ⟨s,os,es⟩ := KP.ordinal_successor_l k oe
  have esub := os.transitive η es.predecessor_mem
  have sx := rd_succ_closed_l k (ja_value_closed_l K oa lx).1 ex es
  have pred x (xr : M.mem x R) : ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M x i t := by
    obtain_dep ⟨i,t,it⟩ := rel.1 x xr
    have ht := rel.2 i t ⟨x,it,xr⟩
    exact ⟨i,ht.1,t,ht.2,it⟩
  obtain_dep ⟨u,gen⟩ := dj_sigma_generated_l Z hw oa lx pred src os (tr _ sx)
    (fun x h => esub x (wk x h)) (fun x h => esub x (oe.transitive _ ke _ h))
    es.predecessor_mem miss query
  obtain_dep ⟨p,px,new⟩ := gen.shift_last_l Z hw oa lx src ex es
  refine ⟨p,px,new,fun x hx => ?_⟩
  obtain_dep ⟨D,b,J,U,cut,ob,ord,seed,hull⟩ := new
  have self : Ra_cut_d R X R := ra_cut_iff_l.mpr fun z =>
    ⟨fun zr => ⟨src.2.1 _ zr,zr⟩,And.right⟩
  have de := ra_cut_unique_l k.1 cut self
  subst D
  obtain_dep ⟨Q,master⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := η) (p := p) hw
  obtain_dep ⟨β,B,d,R',red⟩ := ra_r1_exists_l Z hw oa lx sub proj master
  have inc : M.MemberSubset β η := fun x xb =>
    (red.height x).mpr ⟨ja_value_ordinals_l K red.index.1 red.level x xb,red.index.1.mem xb⟩
  obtain_dep ⟨P,pb,fin,low,test⟩ :=
    red.hull_name_l Z hw oa lx src (fun _ _ => Iff.rfl) proj ob ord seed hull hx
  exact ⟨P,ja_value_mono_l K inc red.level ll _ pb,fin,low,test⟩

end YesMetaZFC.SetTheory.InnerModel
