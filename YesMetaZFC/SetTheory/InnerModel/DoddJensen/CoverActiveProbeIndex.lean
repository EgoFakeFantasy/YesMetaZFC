import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeFix

/-! # 在比较给出的低秩区间内反读后继基数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {D X U δ Y V c R d S j ζ η η' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Spred_s0map_d.probe_index_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (g : Spred_s0map_d I c R d S j sx.1 sy.1)
    (st : Dj_stage_d D X U) (end' : Dj_stage_d δ Y V)
    (dd : Rd_entry_d D δ j) (ee : Rd_entry_d η' η j)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (ze : M.mem ζ η) (ed : M.mem η δ)
    (card : Dj_no_collapse_d k η Y)
    (number : ∀ ξ, M.mem ξ η → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ)
    (low : ∀ ⦃r W⦄, (M.mem r D ∨ r = D) → (M.mem r δ ∨ r = δ) →
      V_d I r W → ∀ ⦃x⦄, M.mem x W → M.mem x Y → M.mem x X) :
    η' = η ∧ ∀ ξ, M.mem ξ η → Rd_entry_d ξ ξ j := by
  obtain_dep ⟨_,oa,lx⟩ := st.level
  obtain_dep ⟨_,_,ly⟩ := end'.level
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have de := (g.mem_l k sx sy ee dd).mpr ed
  have zd := (g.mem_l k sx sy zz dd).mpr (end'.ordinal.transitive η ed ζ ze)
  have sub : M.mem D δ ∨ D = δ := (g.ordinal_progress_l Z sx sy tx ty st.ordinal dd).symm
  obtain_dep ⟨W,rk⟩ := ZF.v_exists_l I Z st.ordinal
  have ix ξ (xe : M.mem ξ η) (xd : M.mem ξ D) :
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ ζ := by
    obtain_dep ⟨f,fy,inj⟩ := number ξ xe
    obtainₛ Q, sq := ⟪ξ ×ₖ ζ⟫
    have qv := ZF.v_product_mem_l I Z rk st.limit_l (ZF.v_ordinal_mem_l I Z rk xd)
      (ZF.v_ordinal_mem_l I Z rk zd) sq
    have fq : M.MemberSubset f Q := by
      intro p pf
      obtain_dep ⟨x,xx,y,yv,pair⟩ := (fn0_of_function_l k inj.1).1 p pf
      exact (sq p).mpr ⟨x,xx,y,yv,pair⟩
    exact ⟨f,low (.inr rfl) sub rk (v_subset_mem_l I rk qv fq) fy,inj⟩
  have eq : η' = η := by
    rcases g.ordinal_progress_l Z sx sy tx ty (st.ordinal.mem de) ee with h | h
    · exact h
    obtain_dep ⟨f,fx,inj⟩ := ix η' h de
    obtain_dep ⟨F,fy,ff⟩ := g.inject.1.2.2 _ fx
    exact (card ζ ze F fy (g.probe_inj_l Z sx sy tx ty ee zz ff inj)).elim
  subst η'
  refine ⟨rfl,?_⟩
  intro ξ xe
  have xd := st.ordinal.transitive η de ξ xe
  obtain_dep ⟨f,fx,inj⟩ := ix ξ xe xd
  exact g.probe_fixed_l Z sx sy tx ty (ja_value_closed_l K oa lx).1 zz fix
    (st.ordinal.mem xd) (tx D st.index ξ xd) fx inj

end YesMetaZFC.SetTheory.InnerModel
