import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveStage

/-! # 活跃长幂的单测度迭代

在已良基坍塌的真实库存上，颜色由原层决定；局部测度测试与背景
可数交合成后得到任意内部序数长的历史，而不是另加可迭代性假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m C : M.Domain}
variable (Z₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l Z₀
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 保留同一主图、同一测度解释和 Π₂ 传递。 -/
theoremₛ Dj_real_d.active_iterable_l (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (kd : M.mem κ δ) (club : Oc_club_filter_d δ C)
    (positive : M.MemberSubset R C) (st : Dj_stage_d δ X R)
    {src : Spred_d I c X R E}
    (real : Dj_real_d k κ L δ δ A j X G T F)
    (main : Dj_principal_d κ δ X G T F m)
    (s : Dj_bounded_map_d X T m) (dd : Rd_entry_d δ d m)
    (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
    (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
    {u} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
    (choice : Dj_choice_d κ L G) :
    ∃ S b V, ∃ dst : Spred_d I b T S V,
      Dj_table_color_d δ j G F R S ∧ Dj_stage_d d T S ∧ Dj_cc_d ω d S ∧
      Dj_iterable_d k d T S ∧ Spred_s1map_d I c E b V m src.1 dst.1 ∧
      Dj_table_push_d k src dst m := by
  obtain_dep ⟨S,sv,color,cc⟩ :=
    real.active_target_l Z₀ hw wd reg kd club positive (hs := src) main s dd trc
  obtain_dep ⟨b,V,dst⟩ := spred_exists_l I Z ⟨d,(s.graph.bound_l dd).2⟩ sv
  have rows : Dj_table_match_d k src dst κ δ G F := by
    intro n φ hp cp ξ xd h hg η rep
    exact real.realize_l Z (real.principal_l Z xd)
      (real.colored_delta_l Z (src := src) (dst := dst) pick trc sub sk ug uid main
        s.source choice color hp cp ξ xd h hg η rep)
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have lev := rows.active_level_l Z real pick hw oa lx
  have push : Dj_table_push_d k src dst m := rows.push_l Z real main pick
  have target := push.active_stage_l Z st s dd lev
  exact ⟨S,b,V,dst,color,target,cc,target.countable_iterable_l Z₀ hw cc,
    rows.elementary_l Z real main,push⟩

end YesMetaZFC.SetTheory.InnerModel
