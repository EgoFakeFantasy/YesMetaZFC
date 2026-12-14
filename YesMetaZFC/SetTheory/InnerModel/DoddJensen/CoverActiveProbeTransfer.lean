import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFactorBound

/-! # 小投影情形下传给同一覆盖壳的接口

源层和长超幂各凝聚一次；所获小生成鼠与 K 目标之间的真图逐点恢复
原长超幂在 η 以下的全部序数值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U α c V β z η ζ δ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_iterable_d.probe_transfer_l {T W θ m} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k δ X U) (sub : M.MemberSubset U X)
    (oa : M.IsOrdinal α) (lx : Ja_value_d U α X) (src : Spred_d I c X U V)
    (lim : M.IsLimitOrdinal η) (ed : M.mem η δ) (ze : M.mem ζ η)
    (card : Dj_no_collapse_d k η X)
    (number : ∀ ξ, M.mem ξ η → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω c X β z) (miss : ¬ M.mem z X)
    (target : Dj_iterable_d k θ T W) (emb : Spred_s1_emb_d I X U T W m)
    (move : Rd_entry_d δ θ m) :
    ∃ D Y V' ν p E N B j, Dj_mouse1_d k ω D Y V' ∧ Dj_gen1_d k ω D Y V' ν p ∧
      M.mem ν η ∧ Dj_mouse1_d k ω E N B ∧ Dj_core_d k ω B ∧ Spred_s1_emb_d I Y V' N B j ∧
      ∀ x, M.mem x η → ∀ y, Rd_entry_d x y m → Rd_entry_d x y j := by
  obtain_dep ⟨D,Y,V',i,ν,p,mouse,gen,ve,_,⟨d,S,h,R,sy,sx,f⟩,_,ee,fix⟩ :=
    it.probe_seed_l Z hw sub oa lx src lim ed ze card number be query miss
  obtain_dep ⟨h',R',e,P,sx',st,g⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx sx'
  obtain_dep ⟨l,map,spec⟩ := spred_s1_comp_l I Z f g
  have comp x y t (xy : Rd_entry_d x y i) (yt : Rd_entry_d y t m) : Rd_entry_d x t l :=
    (spec x t).mpr ⟨f.inject.1.input_mem_of_pairMember xy,y,xy,yt⟩
  obtain_dep ⟨γ,_,eg⟩ := g.inject.1.2.2 η (f.inject.1.output_mem_of_pairMember ee)
  have gt := ((g.s0_l I).mem_l k sx st eg move).mp ed
  have shift : Spred_s1_emb_d I Y V' T W l := ⟨d,S,e,P,sy,st,map⟩
  obtain_dep ⟨E,N,B,j,fin,cb,out,recover⟩ := shift.factor_bound_l Z hw (mouse.2.1.stage_l Z) gen
    target ve (comp _ _ _ ee eg) gt
  exact ⟨D,Y,V',ν,p,E,N,B,j,mouse,gen,ve,fin,cb,out,
    fun x xe y xy => recover _ xe _ (comp _ _ _ (fix x xe) xy)⟩

end YesMetaZFC.SetTheory.InnerModel
