import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReassembly
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStackMatch

/-! # 首个拉回的主码确属可回读的归约链

记录两行：较早的 L 行上登记基谓词，后继行登记拉回的主码。
无需假设主码本身属于拉回的 Jensen 层。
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


theoremₛ Ra_r1_d.window_ledger_l {l N b}
    (hw : M.IsOmega ω)
    (ol : M.IsOrdinal L) (lf : Ja_value_d B L F)
    (sf : Spred_d I l F B N) (bf : M.mem b F)
    (h : Ra_r1_d k ω B L l F ν b α X U c R) :
    ∃ τ T g, M.IsOrdinal τ ∧ (∀ x, M.mem x τ → M.mem x L ∨ x = L) ∧
      Dj_window_stack_d k B τ T g ∧ M.mem τ T ∧ Rd_entry_d τ U g := by
  obtain_dep ⟨τ,ot,step⟩ := KP.ordinal_successor_l k ol
  obtainₛ T, pair := ⟪{L,τ}⟫
  have lT : M.mem L T := (pair L).mpr (.inl rfl)
  have tT : M.mem τ T := (pair τ).mpr (.inr rfl)
  obtain_dep ⟨a,ha⟩ := I.total L B
  obtain_dep ⟨b',hb⟩ := I.total τ U
  obtainₛ g, read := ⟪{a,b'}⟫
  have lb : Rd_entry_d L B g := ⟨a,ha,(read a).mpr (.inl rfl)⟩
  have tu : Rd_entry_d τ U g := ⟨b',hb,(read b').mpr (.inr rfl)⟩
  refine ⟨τ,T,g,ot,fun x xt => ((step x).mp xt).imp_right (Z.1.eq_of_same_members x L),
    dj_window_stack_l Z hw ot ?_,tT,tu⟩
  intro i _ Q iq
  obtain_dep ⟨c',hc',cg⟩ := iq
  rcases (read c').mp cg with rfl | rfl
  · exact .inl (kpair_injective_l M hc' ha).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hc' hb
  exact .inr ⟨L,B,L,F,l,N,ν,b,α,X,c,R,step.predecessor_mem,lT,lb,step.predecessor_mem,
    lf,sf,ja_value_closed_l K ol lf,bf,h⟩

end YesMetaZFC.SetTheory.InnerModel
