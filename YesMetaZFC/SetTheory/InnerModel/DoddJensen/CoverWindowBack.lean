import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSeal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStatic

/-! # 对任意实际坍塌的恢复证明可内化；不把满足关系放在元层归纳。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z




theoremₛ dj_window_receipt_l (accept : M.Domain → M.Domain → M.Domain → Prop)
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (sy : Spred_d I d Y V S) (py : M.mem p Y)
    (restore : ∀ {γ X B c U R j}, M.IsOrdinal γ → Ja_value_d B γ X →
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 sy.1 →
      (∃ x, Rd_entry_d x p j) → Rd_entry_d B A j → accept X B U) :
    Dj_window_receipt_d k ω A Y V d p accept := by
  refine ⟨py,?_⟩
  intro W pw aw test X F B U tx fn onto mem ab pre
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨m,L,sub⟩ := smdl_substructure_l I Z sy.1 test.1 ⟨p,pw⟩
  obtain_dep ⟨X',U',F',j,tx',iso,emb,bij,inv,pred⟩ :=
    spred_s1sub_collapse_l Z hw ty sy sub (test.elementary_l Z hw sy ty sub)
  have map : Mc_map_d W X F := ⟨fn,onto,mem⟩
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l K map iso.toMc_map_d tx tx'
  have e := Z.1.eq_of_same_members U U' (fun y => (pre y).trans (pred y).symm)
  subst U'
  obtain_dep ⟨c,R,d',S',sx,sy',f⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy sy'
  have ba := (inv A B).mpr ab
  have bx := f.inject.1.input_mem_of_pairMember ba
  have ay := test.1 A aw
  obtain_dep ⟨l,N,src⟩ := spred_exists_l I Z ⟨B,bx⟩ (tx B bx)
  obtain_dep ⟨r,T,dst⟩ := spred_exists_l I Z ⟨A,ay⟩ (ty A ay)
  have orig : Spred_s1_emb_d I X B Y A j :=
    ⟨l,N,r,T,src,dst,f.window_static_l Z sx sy tx ty ba src dst⟩
  obtain_dep ⟨γ,og,lx⟩ := spred_sigma1_condensation_l I Z hw tx ob ly orig
  obtain_dep ⟨x,_,xp⟩ := bij.2 p pw
  exact restore og lx sx f ⟨x,xp⟩ ba

end YesMetaZFC.SetTheory.InnerModel
