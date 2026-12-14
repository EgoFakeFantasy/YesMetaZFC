import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPredicate

/-! # 大关系作初始颜色及已着色层的实际实现

低部与完整反射图分开；新颜色的解释仅用在整个 η 上送出的关系，
没有假设该关系也是低部图的输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν Q m r N p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw


variable {a b : Core.Domain} (lim : M.IsLimitOrdinal κ) (la : M.IsLimitOrdinal a.val)
    (ob : M.IsOrdinal b.val) (next : Core.IsHartogsNumber J b a)
    (h : Lr_map_d k ω B j Φ) (link : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y j)
    (image : Rd_entry_d η b.val j) (rel : M.IsSetRelationOn I R η)
    (rs : Rd_entry_d R S j) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η E)
    (out : ¬ M.mem η E) (all : M.MemberSubset b.val F)
    (target : Dj_host_d a.val F) (cf : Dj_core_d k ω F)
    (co : Ra_cofinal_d F r)
    (oa : M.IsOrdinal α) (lh : Ja_value_d R α H) (kh : M.mem κ H)
    (rh : M.mem R H) (eh : M.mem η H)
    (low : ∀ x, M.mem x H → Ra_bounded_d κ x → M.mem x E)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ κ)
    (extend : ∀ {T m}, Dj_bounded_map_d H T m →
      (∀ u v, M.mem u H → Ra_bounded_d κ u → Rd_entry_d u v r → Rd_entry_d u v m) →
      ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m)
    (ke : M.mem κ η) (frame : Dj_frame_d k κ E a.val F r)
    (ka : M.mem κ a.val) (ch : Dj_core_d k ω H)
include lim la ob next h link image rel rs le ll out all target cf co oa lh kh rh eh low num extend
  ke frame ka ch

theoremₛ Dj_color_guard_d.window_origin_l (src : Spred_d I c H R N)
    (cs : Dj_core_d k ω S) : Dj_color_guard_d k ω κ R E a.val r c H R := by
  intro G input T W raw
  obtain_dep ⟨m,tab⟩ :=
    input.table_l Z (hs := src) hw ke le ll lim frame ka oa lh kh rh ch raw
  have code := (tab.window_predicate_l Z hw lim la ob next h link image rel rs le.1 ll
    out all target cf co oa lh kh rh eh low num extend).1
  exact ⟨S,cs,(tab.real.trans_l Z) _ (tab.main.1.bound_l code).2,tab.real.color_l Z tab.main code⟩

theoremₛ Dj_color_guard_d.window_active_l {src : Spred_d I c H U N} {G}
    (inc : M.MemberSubset E H) (guard : Dj_color_guard_d k ω κ R E a.val r c H U)
    (input : Dj_color_input_d k ω κ R E c H U G)
    (raw : Dj_ext_raw_d k κ a.val r G T W) :
    ∃ m V e P, ∃ dst : Spred_d I e T V P, Dj_color_table_d k ω κ R E a.val F r src G T W m ∧
      Dj_core_d k ω V ∧ Dj_table_color_d a.val r G W U V ∧
      Spred_s1map_d I c N e P m src.1 dst.1 ∧ Dj_table_push_d k src dst m ∧
      Dj_bounded_map_d H T m ∧ Rd_entry_d R S m ∧ Rd_entry_d η b.val m ∧ Ra_level_d S T ∧
      (∀ u, M.mem u T → Ra_bounded_d a.val u → M.mem u F) ∧
      (∀ x y, Rd_entry_d x y r → Rd_entry_d x y m) ∧
      ∃ e₀ L₀, ∃ base : Spred_d I e₀ H R L₀, ∃ e₁ L₁, ∃ other : Spred_d I e₁ T S L₁,
        Spred_s1map_d I e₀ L₀ e₁ L₁ m base.1 other.1 ∧ Dj_table_push_d k base other m := by
  obtain_dep ⟨m,tab⟩ := input.table_l Z (hs := src) hw ke le ll lim frame ka oa lh kh rh ch raw
  obtain_dep ⟨V,cv,vt,col⟩ := guard G input T W raw
  obtain ⟨code,hit,lev,land,same⟩ := tab.window_predicate_l Z hw lim la ob next h link
    image rel rs le.1 ll out all target cf co oa lh kh rh eh low num extend
  obtain_dep ⟨S',s,_,code',_,_,base⟩ := tab.window_table_l Z hw lim oa lh kh rh la
  obtain rfl := (fn0_function_l k s.graph).1.2 R S' S code' code
  obtain_dep ⟨e,P,dst⟩ := spred_exists_l I Z ⟨_,(s.graph.bound_l hit).2⟩ vt
  obtain_dep ⟨g,gu,id⟩ := tab.id
  obtain ⟨elem,push⟩ := tab.real.colored_transfer_l Z (src := src) (dst := dst)
    tab.pick tab.trc inc ((ja_value_trans_l K lh) _ kh) gu id tab.main (ja_value_trans_l K lh)
    tab.choice col
  exact ⟨m,V,e,P,dst,tab,cv,col,elem,push,s,code,hit,lev,land,same,base⟩

end YesMetaZFC.SetTheory.InnerModel
