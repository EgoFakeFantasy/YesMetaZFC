import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStackMatch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections

/-! # 自映射不能压低原层的参数

比较采用由基关系 A 确定的规范微层良序，而非新增谓词的良序。
用真实下降点集合的最小元，不要求外部模型良基或 ω 标准。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (k : M.Models KP) in
set_predicate Dj_window_gen_d / dj_window_gen_m (ω d X θ p) in M using k, k.1, (kp_pair_l k) :=
  ⟪∀ y ∈ X, ∃ a n F r i m s, Ss1_formula_d(ω,a,n,F,r) ∧ i ∈ ω ∧ m ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s,m,θ) ∧
    ∀ z ∈ X, Ssk_wit_d(ω,d,X,p,a,i,s,z) ↔ esp_eq(z,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


/-- 同一相对层上的有界初等图对原层内部规范良序不下降。 -/
theoremₛ Spred_s0map_d.window_order_l
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (op : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (sx : Spred_d I c X A R) (h : Spred_s0map_d I c R c R j sx.1 sx.1)
    (up : Rd_entry_d u p j) : ¬ Rd_entry_d p u L := by
  have wo := (ra_order_coherence_l K op ord).2.1
  intro lt
  obtainₛ D, read := ⟪x ∈ X | ∃ y, rd_entry0_sat_l(x,y,j) ∧ rd_entry0_sat_l(y,x,L)⟫
  have sub : M.MemberSubset D X := fun x dx => ((read x).mp dx).1
  have du := (read u).mpr ⟨h.inject.1.input_mem_of_pairMember up,p,up,lt⟩
  obtain_dep ⟨x,dx,min⟩ := wo.least D sub ⟨u,du⟩
  obtain_dep ⟨xx,y,xy,yx⟩ := (read x).mp dx
  have yy := h.inject.1.output_mem_of_pairMember xy
  obtain_dep ⟨z,_,yz⟩ := h.inject.1.2.2 y yy
  have zy := (h.order_l Z oa lx oa lx op ord op ord sx sx yz xy).mp yx
  have dy := (read y).mpr ⟨yy,z,yz,zy⟩
  rcases (min y dy).imp_left (Z.1.eq_of_same_members x y) with eq | rel
  · exact wo.linear.2.1.1 y yy (eq ▸ yx)
  exact wo.linear.2.1.1 y yy (wo.linear.2.1.2 y yy x xx y yy yx rel)

/-- 允许额外真限制 D，例如 D 只含以基关系作首坐标的有序对。 -/
theoremₛ dj_window_best_l
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (px : M.mem p X) (pd : M.mem p D) (gen : Ra_r1_gen_d k ω d X θ p) :
    ∃ u, M.mem u X ∧ M.mem u D ∧ Ra_r1_gen_d k ω d X θ u ∧
      ∀ {c R j v}, ∀ sx : Spred_d I c X A R, Spred_s0map_d I c R c R j sx.1 sx.1 →
        Rd_entry_d v u j → M.mem v D → Ra_r1_gen_d k ω d X θ v → v = u := by
  obtain_dep ⟨γ,L,op,ord⟩ := ja_order_rep_l Z oa lx
  have wo := (ra_order_coherence_l K op ord).2.1
  obtainₛ T, read := ⟪x ∈ X | x ∈ D ∧ Dj_window_gen_d(ω,d,X,θ,x)⟫
  have sub : M.MemberSubset T X := fun x dx => ((read x).mp dx).1
  have tp := (read p).mpr ⟨px,pd,gen⟩
  obtain_dep ⟨u,tu,least⟩ := wo.least T sub ⟨p,tp⟩
  obtain ⟨ux,ud,names⟩ := (read u).mp tu
  refine ⟨u,ux,ud,names,?_⟩
  intro c R j v sx h vu vd gn
  have tv := (read v).mpr ⟨h.inject.1.input_mem_of_pairMember vu,vd,gn⟩
  rcases (least v tv).imp_left (Z.1.eq_of_same_members u v) with eq | lt
  · exact eq.symm
  exact (h.window_order_l Z oa lx op ord sx vu lt).elim

end YesMetaZFC.SetTheory.InnerModel
