import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLiftTable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDescent

/-! # 任意指定代表族：直接从项板的下降列抽出两个内部函数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


variable (p : M.Models KP) in
set_predicate Dj_band_drop_d / dj_band_drop_m (ω κ j δ G) in M using p,p.1 :=
  ⟪∃ F T, Fn0_d(ω,G,F) ∧ Fn0_d(ω,δ,T) ∧
    ∀ n ∈ ω, ∀ m, KP.succ0_sat_l(m,n) → ∀ f g ξ η,
      rd_entry0_sat_l(n,f,F) → rd_entry0_sat_l(m,g,F) →
      rd_entry0_sat_l(n,ξ,T) → rd_entry0_sat_l(m,η,T) →
      Dj_term_lt_d(κ,j,g,η,f,ξ)⟫

include C

theoremₛ dj_band_rows_drop_l
    (prod : M.IsCartesianProduct I B G δ)
    (edge : ∀ p q, Rd_entry_d p q R ↔ M.mem p B ∧ M.mem q B ∧ Dj_ext_edge_d κ j p q)
    (seq : Fn0_d ω B S) (drop : Wf_desc_d R S) :
    Dj_band_drop_d ω κ j δ G := by
  have row i (iw : M.mem i ω) : ∃ t f x, Rd_entry_d i t S ∧ M.mem f G ∧ M.mem x δ ∧ KPair_d M t f x := by
    obtain_dep ⟨t,tb,it⟩ := seq.2.1 i iw
    obtain_dep ⟨f,fg,x,xd,tag⟩ := (prod t).mp tb
    exact ⟨t,f,x,it,fg,xd,tag⟩
  have unique {i t u f g x y} (it : Rd_entry_d i t S) (iu : Rd_entry_d i u S)
      (left : KPair_d M t f x) (right : KPair_d M u g y) : f = g ∧ x = y :=
    kpair_injective_l M ((fn0_function_l k seq).1.2 i t u it iu ▸ left) right
  obtainₛ T, tn, coords := ⟪i ∈ ω ↦ x ∈ δ | x ∈ δ ∧ ∃ t, rd_entry0_sat_l(i,t,S) ∧
    ∃ f ∈ G, kpair0_sat_l(t,f,x)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨t,f,x,it,fg,xd,tag⟩ := row i iw
    exact ⟨x,xd,t,it,f,fg,tag⟩
  case unique =>
    rintro i _ x y ⟨_,t,it,_,_,tag⟩ ⟨_,u,iu,_,_,tag'⟩
    exact (unique it iu tag tag').2
  obtainₛ F, fn, read := ⟪i ∈ ω ↦ f ∈ G | f ∈ G ∧ ∃ t, rd_entry0_sat_l(i,t,S) ∧
    ∃ x ∈ δ, kpair0_sat_l(t,f,x)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨t,f,x,it,fg,xd,tag⟩ := row i iw
    exact ⟨f,fg,t,it,x,xd,tag⟩
  case unique =>
    rintro i _ f g ⟨_,t,it,_,_,tag⟩ ⟨_,u,iu,_,_,tag'⟩
    exact (unique it iu tag tag').1
  have term i f ξ (if' : Rd_entry_d i f F) (ix : Rd_entry_d i ξ T) :
      ∃ t, Rd_entry_d i t S ∧ KPair_d M t f ξ := by
    obtain_dep ⟨_,_,t,it,_,_,tag⟩ := (read i f).mp if'
    obtain_dep ⟨_,_,u,iu,_,_,tag'⟩ := (coords i ξ).mp ix
    exact ⟨t,it,(unique it iu tag tag').2 ▸ tag⟩
  refine ⟨F,T,fn0_of_function_l k fn,fn0_of_function_l k tn,?_⟩
  intro n _ m mn f g ξ η nf mg nx my
  obtain_dep ⟨a,na,tag⟩ := term n f ξ nf nx
  obtain_dep ⟨b,mb,tag'⟩ := term m g η mg my
  let src : Dj_term_m G δ := ⟨f,ξ,fn.output_mem_of_pairMember nf,tn.output_mem_of_pairMember nx⟩
  let dst : Dj_term_m G δ := ⟨g,η,fn.output_mem_of_pairMember mg,tn.output_mem_of_pairMember my⟩
  exact (Dj_term_m.test_iff_l (x := dst) (y := src) tag' tag).mp
    ((edge b a).mp (drop n m a b mn na mb)).2.2

end YesMetaZFC.SetTheory.InnerModel
