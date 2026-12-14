import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore

/-! # 主码闭壳的实际坍塌

先用顺从主码 V 的真实内公式得传递坍塌，再取同一图上 A 的原像。
原基上的凝聚只用于这张带内参数的图；V 不需要属于 Y。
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


theoremₛ Ra_sw_hull_d.window_kernel_l {σ v}
    (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (ay : M.mem A Y)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β Y L)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y)
    (h : Ra_sw_hull_d k ω V Y L T H) (tr : M.TransitiveSet σ)
    (seed : ∀ x, M.mem x T ↔ M.mem x σ ∨ x = p)
    (tag : KPair_d M p A v) :
    ∃ b X B U c R j q w, M.IsOrdinal b ∧ M.MemberSubset b α ∧ Ja_value_d B b X ∧
      Ra_closed_d U X ∧ M.IsSetBijectionFromTo I j X H ∧
      ∃ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 sy.1 ∧
        Spred_s1_emb_d I X B Y A j ∧ (∀ x, M.mem x σ → Rd_entry_d x x j) ∧
        Rd_entry_d q p j ∧ KPair_d M q B w ∧ Rd_entry_d B A j ∧ Rd_entry_d w v j := by
  have ph := h.1 p ((seed p).mpr (.inr rfl))
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨l,N,sub⟩ := smdl_substructure_l I Z sy.1 h.2.1.1 ⟨p,ph⟩
  have basic := spred_s1sub_of_witness_l k sy sub
    (fun hp cp => h.2.1.window_witness_l Z hw oa ly ob ord sy amen ph hp cp)
  obtain_dep ⟨X,U,F,j,tx,iso,emb,bij,inv,_⟩ := spred_s1sub_collapse_l Z hw ty sy sub basic
  have closed := spred_s1_rud_closed_l I k emb tx ty amen
  obtain_dep ⟨c,R,d',S',sx,sy',f⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy sy'
  obtain_dep ⟨q,_,qp⟩ := bij.2 p ph
  obtain_dep ⟨B,w,ba,wv,tag'⟩ := (f.s0_l I).kpair_preimage_l k sx sy tx ty qp tag
  have bx := f.inject.1.input_mem_of_pairMember ba
  obtain_dep ⟨e,W,src⟩ := spred_exists_l I Z ⟨B,bx⟩ (tx B bx)
  obtain_dep ⟨t,P,dst⟩ := spred_exists_l I Z ⟨A,ay⟩ (ty A ay)
  have orig : Spred_s1_emb_d I X B Y A j :=
    ⟨e,W,t,P,src,dst,f.window_static_l Z sx sy tx ty ba src dst⟩
  obtain_dep ⟨b,ob',lx⟩ := spred_sigma1_condensation_l I Z hw tx oa ly orig
  have low := spred_sigma1_height_l I Z ob' oa lx ly orig
  refine ⟨b,X,B,U,c,R,j,q,w,ob',low,lx,closed,bij,sx,f,orig,?_,qp,tag',ba,wv⟩
  have sh : M.MemberSubset σ H := fun x xs => h.1 x ((seed x).mpr (.inl xs))
  intro x xs
  obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (sh x xs)
  have eq := mc_fixed_transitive_l K tr sh xs (iso.toMc_map_d.canonical_l K tx xy)
  exact (inv x x).mpr (eq.symm ▸ xy)

end YesMetaZFC.SetTheory.InnerModel
