import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClubTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable

/-! # 宽极限临界点处的测度迹与初段比较

不要求临界点在背景中是正则基数。极限历史中的正集包含临界点列值域的
一段尾部；再用背景 club 滤子中任一内列具有公共点，排除相反真值。
这样两个载体都重写成同一谓词下的 Jensen 层，而非仅比较各自的高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

/-- 只用对象模型内的一条两值列。 -/
theoremₛ Dj_cc_d.meet_l (Z : M.Models ZF) {ω κ F A B}
    (hw : M.IsOmega ω) (cc : Dj_cc_d ω κ F) (af : M.mem A F) (bf : M.mem B F) :
    ∃ x, M.mem x A ∧ M.mem x B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨s,succ,sw⟩ := hw.1.2 o ow
  obtainₛ g, fg, val := ⟪i ∈ ω ↦ x ∈ F | (i ∈ s ∧ x = A) ∨ (i ∉ s ∧ x = B)⟫ using I
  case total =>
    intro i _
    by_cases h : M.mem i s
    · exact ⟨A, .inl ⟨h,rfl⟩⟩
    · exact ⟨B, .inr ⟨h,rfl⟩⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with ⟨p,hx⟩ | ⟨p,hx⟩ <;> rcases hy with ⟨q,hy⟩ | ⟨q,hy⟩
    · exact hx.trans hy.symm
    · exact (q p).elim
    · exact (p q).elim
    · exact hx.trans hy.symm
  case bound => exact fun _ _ _ h => h.elim (fun h => h.2.symm ▸ af) (fun h => h.2.symm ▸ bf)
  obtain_dep ⟨x,_,hit⟩ := cc g (fn0_of_function_l k fg)
  exact ⟨x,hit o A ((val o A).mpr ⟨ow,.inl ⟨succ.predecessor_mem,rfl⟩⟩),
    hit s B ((val s B).mpr ⟨sw,.inr ⟨KP.mem_irrefl_d k s,rfl⟩⟩)⟩

/-- 不用正则性，极限站的测度中每个集合都含有背景 club。 -/
theoremₛ Dj_history_d.station_positive_l (Z : M.Models ZF)
    {D X U α L Q G K V j b Y W d S F}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (lim : M.IsLimitOrdinal j) (sj : Dj_at_d Q K V j b Y W d S)
    (club : Oc_club_filter_d b F) : M.MemberSubset W Y ∧ M.MemberSubset W F := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨_,C,cof,norm,ran,read⟩ := h.critical_sequence_l Z lim sj.1
  have hC := oc_normal_range_club_l I Z cof norm ran
  have hj := (h.index_domain j).mpr ⟨b,sj.1⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,model,_⟩ := h.limit_access_l Z hj lim sj
  have st := (h.stages j b Y W d S sj).1
  refine ⟨model.2.1,?_⟩
  intro A aw
  have sub := st.ultra.base.bounds A aw
  obtain_dep ⟨i,hi,tail⟩ := h.limit_measure_tail_l Z lim sj (model.2.1 A aw) sub
  obtain_dep ⟨a,ia⟩ := (h.index_domain i).mp (h.diagram.order.ordinal.transitive j hj i hi)
  have ab := h.index_lt_l Z hi ia sj.1
  obtainₛ T, cut := ⟪x ∈ C | a ∈ x⟫
  have hT : Oc_club_d b T := by
    refine ⟨⟨fun x xt => hC.1.1 x ((cut x).mp xt).1,?_⟩,?_⟩
    · intro x xb acc
      obtain_dep ⟨y,yx,yt⟩ := acc.1
      refine (cut x).mpr ⟨hC.1.2 x xb ⟨⟨y,yx,((cut y).mp yt).1⟩,?_⟩,
        (st.ordinal.mem xb).transitive y yx a ((cut y).mp yt).2⟩
      intro u ux
      obtain_dep ⟨v,vx,uv,vt⟩ := acc.2 u ux
      exact ⟨v,vx,uv,((cut v).mp vt).1⟩
    · intro x xb
      rcases st.ordinal.compare_eq_l Z.1 xb ab with eq | xa | ax
      · obtain_dep ⟨y,yC,ay⟩ := hC.2 a ab
        exact ⟨y,(cut y).mpr ⟨yC,ay⟩,eq.symm ▸ ay⟩
      · obtain_dep ⟨y,yC,ay⟩ := hC.2 a ab
        exact ⟨y,(cut y).mpr ⟨yC,ay⟩,(st.ordinal.mem (hC.1.1 y yC)).transitive a ay x xa⟩
      · obtain_dep ⟨y,yC,xy⟩ := hC.2 x xb
        exact ⟨y,(cut y).mpr ⟨yC,(st.ordinal.mem (hC.1.1 y yC)).transitive x xy a ax⟩,xy⟩
  refine (club A).mpr ⟨sub,T,hT,?_⟩
  intro x xt
  obtain ⟨xC,ax⟩ := (cut x).mp xt
  obtain_dep ⟨t,ht,tx⟩ := (read x).mp xC
  have le : i = t ∨ M.mem i t := by
    rcases lim.1.compare_eq_l Z.1 hi ht with eq | it | ti
    · exact .inl eq
    · exact .inr it
    · exact (KP.mem_irrefl_d k x ((st.ordinal.mem (hC.1.1 x xC)).transitive a ax x
        (h.index_lt_l Z ti tx ia))).elim
  exact (tail t x ht le tx).mp aw

/-- 同一背景滤子既承载正集，又有内部列交，故在此层上的迹恰为原测度。 -/
theoremₛ Dj_stage_d.measured_level_l (Z : M.Models ZF) {ω κ X U F}
    (hw : M.IsOmega ω) (club : Oc_club_filter_d κ F) (cc : Dj_cc_d ω κ F)
    (st : Dj_stage_d κ X U) (ux : M.MemberSubset U X) (pos : M.MemberSubset U F) :
    Ra_cut_d F X U ∧ Ra_level_d F X := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have cut : Ra_cut_d F X U := by
    refine ⟨fun A au => ⟨ux A au,pos A au⟩,?_⟩
    intro A ax af
    obtain_dep ⟨d,dx,diff⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) oa lx).1.exists_l
      k .diff st.index ax st.index
    rcases st.ultra.decides A d ax ((club A).mp af).1 dx diff with au | du
    · exact au
    obtain_dep ⟨x,xa,xd⟩ := cc.meet_l Z hw af (pos d du)
    exact (((diff x).mp xd).2 xa).elim
  exact ⟨cut,a,oa,ja_value_congr_l (ZF.models_kpi_l Z) oa lx
    (fun x xx => ⟨fun u => pos x u,cut.2 x xx⟩)⟩

/-- 同一临界点的两个载体：极限站与正的局部测度层，连同谓词可比。 -/
theoremₛ Dj_history_d.wide_compare_l (Z : M.Models ZF)
    {ω D X U α L Q G K V j b Y W d S F A R}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal j) (sj : Dj_at_d Q K V j b Y W d S)
    (club : Oc_club_filter_d b F) (cc : Dj_cc_d ω b F)
    (st : Dj_stage_d b A R) (ra : M.MemberSubset R A) (pos : M.MemberSubset R F) :
    Dj_initial_d A R Y W ∨ Dj_initial_d Y W A R := by
  obtain ⟨wy,wf⟩ := h.station_positive_l Z lim sj club
  obtain_dep ⟨cw,x,ox,lx⟩ := (h.stages j b Y W d S sj).1.measured_level_l Z hw club cc wy wf
  obtain_dep ⟨cr,y,oy,ly⟩ := st.measured_level_l Z hw club cc ra pos
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with eq | lt | gt
  · subst y
    exact .inl (dj_initial_of_cut_l Z oy ox (fun _ p => p) ly lx cr cw)
  · exact .inr (dj_initial_of_cut_l Z ox oy (oy.transitive x lt) lx ly cw cr)
  · exact .inl (dj_initial_of_cut_l Z oy ox (ox.transitive y gt) ly lx cr cw)

end YesMetaZFC.SetTheory.InnerModel
