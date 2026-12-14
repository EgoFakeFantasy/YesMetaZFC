import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowKernel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 将可能含边界本身的任意生成集改为严格下支撑

把边界和旧参数打成一个有序对。由原生 Σ₁ 壳的逆坍塌解出两分量，
从而同一规范顺序对新种子的最小闭壳仍然恰是原层。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_generated_d.window_support_l {σ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (la : Ja_value_d R α H)
    (src : Spred_d I c H R S) (sh : M.mem σ H)
    (bound : ∀ i, M.mem i s → M.mem i σ ∨ i = σ)
    (rb : M.mem R H) (ph : M.mem p H)
    (gen : Ra_generated_d k ω R H s p) :
    ∃ q β L T, M.mem q H ∧ KPair_d M q σ p ∧ M.IsOrdinal β ∧ Ra_order_value_d R β H L ∧
      (∀ x, M.mem x T ↔ M.mem x σ ∨ x = q) ∧ Ra_sw_hull_d k ω R H L T H := by
  obtain_dep ⟨A,β,L,U,cut,ob,order,seed,old⟩ := gen
  have tr := ja_value_trans_l K la
  have eq := Z.1.eq_of_same_members A R fun x =>
    ((ra_cut_iff_l.mp cut) x).trans ⟨And.right,fun xr => ⟨tr R rb x xr,xr⟩⟩
  subst A
  obtain_dep ⟨q,tag⟩ := I.total σ p
  have qh := (ja_value_closed_l K oa la).1 .opair σ p σ sh ph sh q (rd_opair_value_l Z.1 tag)
  obtainₛ T, read := ⟪σ ∪ {q}⟫
  have sub : M.MemberSubset T H := fun x hx =>
    ((read x).mp hx).elim (tr σ sh x) (fun e => e.symm ▸ qh)
  obtain_dep ⟨W,h⟩ := dj_window_kernel_l Z ω R L sub
  have qw := h.1 q ((read q).mpr (.inr rfl))
  obtain_dep ⟨l,N,u⟩ := smdl_substructure_l I Z src.1 h.2.1.1 ⟨q,qw⟩
  have basic := spred_s1sub_of_witness_l k src u
    (fun a b => h.2.1.window_witness_l Z hw oa la ob order src (ja_value_closed_l K oa la) qw a b)
  obtain_dep ⟨X,B,F,j,tx,_,emb,bij,_⟩ := spred_s1sub_collapse_l Z hw tr src u basic
  obtain_dep ⟨c',S',d,D,sx,sy,f⟩ := emb
  obtain_dep ⟨v,_,vq⟩ := bij.2 q qw
  obtain_dep ⟨_,_,fs,fp,_⟩ := (f.s0_l I).kpair_preimage_l k sx sy tx tr vq tag
  have inside : M.MemberSubset U W := by
    intro x xu
    rcases (seed x).mp xu with xs | rfl
    · rcases bound x xs with small | rfl
      · exact h.1 x ((read x).mpr (.inl small))
      · exact bij.1.1.output_mem_of_pairMember fs
    · exact bij.1.1.output_mem_of_pairMember fp
  have full := Z.1.eq_of_same_members W H fun x =>
    ⟨h.2.1.1 x,old.2.2 W inside h.2.1 x⟩
  exact ⟨q,β,L,T,qh,tag,ob,order,read,full ▸ h⟩


end YesMetaZFC.SetTheory.InnerModel
