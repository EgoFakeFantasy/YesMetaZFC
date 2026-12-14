import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowKernel

/-! # 顺从层的实际双语核与一阶回拉输入

主码 U 在 X 上是顺从谓词，不要求 U 属于 X。
列截面闭性从 X 的真实序数高度和 U 的顺从性推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_primary_l {σ v}
    (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (ay : M.mem A Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y)
    (tr : M.TransitiveSet σ) (low : M.MemberSubset σ Y)
    (py : M.mem p Y) (tag : KPair_d M p A v) :
    ∃ T β L H b X B U c R j q w ν,
      (∀ x, M.mem x T ↔ M.mem x σ ∨ x = p) ∧
      M.IsOrdinal β ∧ Ra_order_value_d A β Y L ∧ Ra_sw_hull_d k ω V Y L T H ∧
      M.IsOrdinal b ∧ M.MemberSubset b α ∧ Ja_value_d B b X ∧
      Ra_closed_d U X ∧ M.IsSetBijectionFromTo I j X H ∧
      Ra_height_d ν X ∧ M.IsLimitOrdinal ν ∧ Ra_column_amen_d X U ν ∧
      ∃ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 sy.1 ∧
        Spred_s1_emb_d I X B Y A j ∧ (∀ x, M.mem x σ → Rd_entry_d x x j) ∧
        Rd_entry_d q p j ∧ KPair_d M q B w ∧ Rd_entry_d B A j ∧ Rd_entry_d w v j := by
  obtainₛ T, seed := ⟪σ ∪ {p}⟫
  have sub : M.MemberSubset T Y := by
    intro x hx
    rcases (seed x).mp hx with xs | rfl
    · exact low x xs
    · exact py
  obtain_dep ⟨β,L,ob,ord⟩ := ja_order_rep_l Z oa ly
  obtain_dep ⟨H,h⟩ := dj_window_kernel_l Z ω V L sub
  obtain_dep ⟨b,X,B,U,c,R,j,q,w,ob',incl,lx,closed,bij,sx,f,base,fix,qp,tag',ba,wv⟩ :=
    h.window_kernel_l Z hw oa ly ay ob ord sy amen tr seed tag
  obtain_dep ⟨ν,m,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob'
  have ht := ja_height_l Z hw ob' m lx
  have on := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) ob' m
  have lim : M.IsLimitOrdinal ν := by
    rcases on.classify k.1 with empty | ⟨i,_,step⟩ | lim
    · obtain_dep ⟨e,_,ew⟩ := hw.1.1
      obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l K
      have bx := f.inject.1.input_mem_of_pairMember ba
      have ex := ja_natural_mem_l Z lx bx ((nat e).mp ((hw'.eq_l Z.1 hw).symm ▸ ew))
      exact (empty e ((ht e).mpr ⟨ex,(hw.isOrdinal k).mem ew⟩)).elim
    · have nx := rd_succ_closed_l k closed.1 ((ht i).mp step.predecessor_mem).1 step
      exact (KP.mem_irrefl_d k ν ((ht ν).mpr ⟨nx,on⟩)).elim
    · exact lim
  have col := closed.column_amen_l (ρ := ν) (fun x hx => ((ht x).mp hx).1)
  exact ⟨T,β,L,H,b,X,B,U,c,R,j,q,w,ν,seed,ob,ord,h,ob',incl,lx,closed,bij,
    ht,lim,col,sx,f,base,fix,qp,tag',ba,wv⟩

end YesMetaZFC.SetTheory.InnerModel
