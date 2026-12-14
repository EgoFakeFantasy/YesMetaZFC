import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeIndex
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePullback

/-! # 真投影落在 η 以下时的小生成鼠

用同一层的四个读码参数及 η 作一次凝聚。共同缺码保证低秩比较方向；
随后用 η 的无坍缩性与逐点小号表排除凝聚图在 η 及以下的所有移动。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U α c V β z η ζ δ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


theoremₛ Dj_iterable_d.probe_seed_l (hw : M.IsOmega ω)
    (it : Dj_iterable_d k δ X U) (sub : M.MemberSubset U X)
    (oa : M.IsOrdinal α) (lx : Ja_value_d U α X) (src : Spred_d I c X U V)
    (lim : M.IsLimitOrdinal η) (ed : M.mem η δ) (ze : M.mem ζ η)
    (card : Dj_no_collapse_d k η X)
    (number : ∀ ξ, M.mem ξ η → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω c X β z) (miss : ¬ M.mem z X) :
    ∃ D Y W j ν p, Dj_mouse1_d k ω D Y W ∧ Dj_gen1_d k ω D Y W ν p ∧
      M.mem ν η ∧ M.mem η D ∧ Spred_s1_emb_d I Y W X U j ∧ Rd_entry_d D δ j ∧
      Rd_entry_d η η j ∧ ∀ ξ, M.mem ξ η → Rd_entry_d ξ ξ j := by
  have st := it.stage_l Z
  have tx := ja_value_trans_l K lx
  have ex := tx δ st.index η ed
  have bx := tx η ex β be
  obtain_dep ⟨u,a,i,s,ux,ax,ix,sx,probe⟩ := dj_cut_probe_l Z hw oa lx src (tx β bx) query
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨P,hP⟩ := I.total u a
  have pm := cl .opair u a u ux ax ux P (rd_opair_value_l Z.1 hP)
  obtain_dep ⟨Q,hQ⟩ := I.total i s
  have qm := cl .opair i s i ix sx ix Q (rd_opair_value_l Z.1 hQ)
  obtain_dep ⟨R,hR⟩ := I.total P Q
  have rm := cl .opair P Q P pm qm pm R (rd_opair_value_l Z.1 hR)
  obtain_dep ⟨L,hL⟩ := I.total η R
  have lm := cl .opair η R η ex rm ex L (rd_opair_value_l Z.1 hL)
  have bound : ∃ γ, M.mem γ η ∧ (M.mem ζ γ ∨ ζ = γ) ∧ (M.mem β γ ∨ β = γ) := by
    rcases lim.1.compare_eq_l Z.1 ze be with e | h | h
    · exact ⟨ζ,ze,.inr rfl,.inr e.symm⟩
    · exact ⟨β,be,.inl h,.inr rfl⟩
    · exact ⟨ζ,ze,.inr rfl,.inl h⟩
  obtain_dep ⟨γ,ge,zg,bg⟩ := bound
  obtain_dep ⟨D,Y,W,j,c',A,V',d,S,mouse,gd,⟨ν,p,step,gen⟩,src',dst,map,⟨_,ll⟩,fix⟩ :=
    it.name_core_l Z hw (st.ordinal.transitive η ed γ ge) lm
  have au : A = U := Z.1.eq_of_same_members A U fun x =>
    ⟨fun h => (src'.1.1 x h).2, fun h => src'.1.2 x (sub x h) h⟩
  subst A
  have model := mouse.2.1.stage_l Z
  obtain_dep ⟨b,ob,ly⟩ := model.level
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨D',_,dd,top,bounds⟩ := st.pullback_critical_l Z src' ob ly dst.2 map
  have eq : D' = D := Z.1.eq_of_same_members D' D fun x =>
    ⟨model.ultra.base.bounds D' top x, bounds D model.ultra.base.top x⟩
  subst D'
  have m := map.s0_l I
  obtain_dep ⟨η',_,ee,rr,_⟩ := m.kpair_preimage_l k dst.2 src'.2 ty tx ll hL
  obtain_dep ⟨_,_,pp,qq,_⟩ := m.kpair_preimage_l k dst.2 src'.2 ty tx rr hR
  obtain_dep ⟨u',a',uu,aa,_⟩ := m.kpair_preimage_l k dst.2 src'.2 ty tx pp hP
  obtain_dep ⟨i',s',ii,ss,_⟩ := m.kpair_preimage_l k dst.2 src'.2 ty tx qq hQ
  have small x (xb : M.mem x β) : Rd_entry_d x x j :=
    fix x (.inl (bg.elim (fun h => (lim.1.mem ge).transitive β h x xb) (fun e => e ▸ xb)))
  have lifted x : M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k Y W x u' a' i' s' := by
    rw [probe x]
    exact and_congr_right fun xb => (map.probe_l Z dst.2 src'.2 ty tx (small x xb) uu aa ii ss).symm
  have bz := st.ordinal.transitive η ed β be
  have bd := (m.mem_l k dst.2 src'.2 (fix β bg) dd).mpr bz
  have low := mouse.2.1.probe_compare_l Z mouse.2.2.1 it bd bz
    (m.inject.1.input_mem_of_pairMember uu) (m.inject.1.input_mem_of_pairMember aa)
    (m.inject.1.input_mem_of_pairMember ii) (m.inject.1.input_mem_of_pairMember ss) lifted miss
  have initial x (xz : M.mem x ζ) : Rd_entry_d x x j :=
    fix x (.inl (zg.elim (fun h => (lim.1.mem ge).transitive ζ h x xz) (fun e => e ▸ xz)))
  obtain ⟨rfl,all⟩ := m.probe_index_l Z dst.2 src'.2 model st dd ee (fix ζ zg) initial ze ed card number low
  exact ⟨D,Y,W,j,ν,p,mouse,gen,oc_succ_in_lim_l k lim ge step,
    (m.mem_l k dst.2 src'.2 ee dd).mpr ed,⟨d,S,c',V',dst.2,src'.2,map⟩,dd,ee,all⟩

end YesMetaZFC.SetTheory.InnerModel
