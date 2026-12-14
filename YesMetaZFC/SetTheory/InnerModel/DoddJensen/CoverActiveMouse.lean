import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRows

/-! # 活跃模型的真实 Σ₁ 长幂

原壳与源模型只须在 κ、κ² 的有界码上一致。代表库存来自内部
Σ₁ 程序，良基性来自原 j 的长良基性，测度迭代性由真实 club 交给出。
尤其不假定目标测度属于 K、目标正则或目标本身是可迭代模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ δ R X L Y α c E j τ C : M.Domain}
variable (Z₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l Z₀
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 同时给出原图的有界码、活跃层比较所需的嵌入以及真正的迭代历史。 -/
theoremₛ Ra_pr1_d.active_mouse_l (hw : M.IsOmega ω) (st : Dj_stage_d δ X R)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ) (club : Oc_club_filter_d δ C)
    (positive : M.MemberSubset R C) (src : Spred_d I c X R E)
    (proj : Ra_pr1_d k ω c X τ) (kp : M.mem κ τ)
    (lim : M.IsLimitOrdinal κ) (old : ∀ x, M.mem x X → Ra_bounded_d κ x → M.mem x L)
    (back : ∀ x, M.mem x L → Ra_bounded_d κ x → M.mem x X)
    (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ) (ld : M.IsLimitOrdinal δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cx : Dj_core_d k ω X) (cr : Dj_core_d k ω R) :
    ∃ G T F m d S b V, ∃ dst : Spred_d I b T S V,
      Dj_sigma_pool_d k ω κ c X G ∧ Dj_color_table_d k ω κ R L δ Y j src G T F m ∧
      Dj_bounded_map_d X T m ∧ Dj_frame_d k κ X δ T m ∧ Rd_entry_d δ d m ∧ M.mem δ d ∧
      (∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      Dj_table_color_d δ j G F R S ∧ Dj_stage_d d T S ∧ Dj_cc_d ω d S ∧
      Dj_iterable_d k d T S ∧ Spred_s1map_d I c E b V m src.1 dst.1 ∧
      Dj_table_push_d k src dst m := by
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have kx := (ja_value_trans_l K lx) _ st.index _ kd
  obtain_dep ⟨G,T,F,m,pool,tab,h⟩ :=
    proj.active_power_l Z₀ hw oa lx src kx kp lim old back s kd wf cx cr
  have real := tab.real
  have main := tab.main
  have choice := tab.choice
  obtain_dep ⟨g,gu,same⟩ := tab.id
  have id i x (ix : Rd_entry_d i x g) : i = x :=
    (fn0_function_l k (real.functions _ gu)).1.2 i i x
      (same _ ((real.functions _ gu).bound_l ix).1) ix
  obtain ⟨move,coords⟩ := real.id_value_l Z main gu id choice kx lim.1 ld.1
  have frame : Dj_frame_d k κ X δ T m :=
    ⟨move,real.principal_inj_l Z main,(ja_value_closed_l K oa lx).1,
      fun d c => real.principal_delta_l Z main choice d c,fun _ h => ja_separation_l Z oa lx h,
      fun φ ρ => ja_uniform_l Z oa lx kx kx φ ρ⟩
  have agree u v (ux : M.mem u X) (b : Ra_bounded_d κ u) (uv : Rd_entry_d u v j) :
      Rd_entry_d u v m := by
    rcases b with h | h
    · exact real.id_subset_l Z main choice gu id coords frame ux h uv
    exact real.id_relation_l Z main choice gu id coords frame ux h uv
  obtain_dep ⟨d,dt,dd⟩ := h.graph.2.1 δ st.index
  obtain_dep ⟨S,sv,color,cc⟩ :=
    real.active_target_l Z₀ hw wd reg kd club positive (hs := src) main h dd tab.trc
  obtain_dep ⟨b,V,dst⟩ := spred_exists_l I Z ⟨d,dt⟩ sv
  have rows : Dj_table_match_d k src dst κ δ G F :=
    real.active_rows_l Z (src := src) (dst := dst) tab.pick tab.trc
      (fun x hl b => back _ hl (.inl b)) (h.source _ kx) gu same main h.source choice color
  have lev := rows.active_level_l Z real tab.pick hw oa lx
  have push : Dj_table_push_d k src dst m := rows.push_l Z real main tab.pick
  have target := push.active_stage_l Z st h dd lev
  exact ⟨G,T,F,m,d,S,b,V,dst,pool,tab,h,frame,dd,(h.member_l move dd).mp kd,agree,
    color,target,cc,target.countable_iterable_l Z₀ hw cc,rows.elementary_l Z real main,push⟩

end YesMetaZFC.SetTheory.InnerModel
