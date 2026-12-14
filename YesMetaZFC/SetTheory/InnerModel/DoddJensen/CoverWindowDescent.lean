import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrigin

/-! # 大基谓词下的终盘与一次主码换层

换层只在两个工作层都含有大关系时使用；最底部窗口 E 自身无需包含
这个关系。终盘直接建在最后一个工作层上，没有用外部良基性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν Q m r N p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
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

variable (wf : Dj_long_wf_d k ω κ r a.val)
include wf

theoremₛ Dj_color_guard_d.window_terminal_l {src : Spred_d I c H U N}
    (guard : Dj_color_guard_d k ω κ R E a.val r c H U)
    (layer : Dj_color_source_d k ω κ R E c H U) :
    ∃ G T W m V e P, ∃ dst : Spred_d I e T V P, Dj_color_table_d k ω κ R E a.val F r src G T W m ∧
      Dj_core_d k ω V ∧ Dj_table_color_d a.val r G W U V ∧
      Spred_s1map_d I c N e P m src.1 dst.1 ∧ Dj_table_push_d k src dst m ∧
      Dj_bounded_map_d H T m ∧ Rd_entry_d R S m ∧ Rd_entry_d η b.val m ∧ Ra_level_d S T ∧
      (∀ u, M.mem u T → Ra_bounded_d a.val u → M.mem u F) ∧
      (∀ x y, Rd_entry_d x y r → Rd_entry_d x y m) ∧
      ∃ e₀ L₀, ∃ base : Spred_d I e₀ H R L₀, ∃ e₁ L₁, ∃ other : Spred_d I e₁ T S L₁,
        Spred_s1map_d I e₀ L₀ e₁ L₁ m base.1 other.1 ∧ Dj_table_push_d k base other m := by
  have am : Ra_closed_d U H := ⟨(ja_value_closed_l K oa lh).1,layer.2.2.1⟩
  obtain_dep ⟨G,pool⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := H)
  obtain_dep ⟨T,W,raw⟩ := wf.amen_raw_l C hw oa lh src am ch layer.2.2.2.2.1 kh pool
  exact ⟨G,T,W,guard.window_active_l Z (src := src) hw lim la ob next h link image rel rs le ll
    out all target cf co oa lh kh rh eh low num extend ke frame ka ch
    layer.2.2.2.2.2.2.1 (.inl ⟨layer,pool⟩) raw⟩

variable {low₀ : Spred_d I d X Q L} {src : Spred_d I c H U N}
local_alias "Low" => smdl_structure_l I (R := L) low₀.1.2.1

theoremₛ Dj_color_guard_d.window_descend_l
    (ox : M.IsOrdinal β) (lx : Ja_value_d R β X) (kx : M.mem κ X)
    (rx : M.mem R X) (cx : Dj_core_d k ω X) (inc : M.MemberSubset E X)
    (ca : Ra_closed_d U H) (xh : M.MemberSubset X H)
    (names : Dj_names_d k ω low₀ src D g)
    (idx : Dj_name_index_d k low₀ κ D g)
    (read : Dj_query_d Low (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val g))
    (guard : Dj_color_guard_d k ω κ R E a.val r c H U)
    (forward : ∀ T m V e P, ∀ dst : Spred_d I e T V P, Dj_core_d k ω V →
      Spred_s1map_d I c N e P m src.1 dst.1 → Dj_table_push_d k src dst m →
      Dj_bounded_map_d H T m → Rd_entry_d R S m → Ra_level_d S T →
      ∀ e₀ L₀, ∀ base : Spred_d I e₀ H R L₀, ∀ e₁ L₁, ∀ other : Spred_d I e₁ T S L₁,
        Spred_s1map_d I e₀ L₀ e₁ L₁ m base.1 other.1 →
        ∃ X' Q', Dj_core_d k ω Q' ∧ M.MemberSubset Q' X' ∧ Dj_color_read_d k src dst m Q X' Q' ∧
          (X = H ∧ X' = T ∨ Rd_entry_d X X' m)) :
    Dj_color_guard_d k ω κ R E a.val r d X Q := by
  intro G input Y W raw
  have tx := ja_value_trans_l K lx
  have th := ja_value_trans_l K lh
  obtain_dep ⟨m,lo⟩ := input.table_l Z (hs := low₀) hw ke le ll lim frame ka ox lx kx rx cx raw
  obtain_dep ⟨V,stock⟩ := dj_named_pool_l Z (ω := ω) (κ := κ) (D := D) (F := g) (C := H) (G := G)
  have top := input.through_l Z hw cx names stock ke le ll ox lx oa lh ca ch kx kh idx
  obtain_dep ⟨T,W',raw'⟩ := wf.program_raw_l C hw ch th kh (G := V)
    (fun u vu => ⟨((stock u).mp vu).1,((stock u).mp vu).2.1⟩)
  obtain_dep ⟨m',U',e,P,dst,hi,cv,col,elem,push,s,code,_,lt,_,_,e₀,L₀,base,e₁,L₁,other,move,_⟩ :=
    guard.window_active_l Z (src := src) hw lim la ob next h link image rel rs le ll
    out all target cf co oa lh kh rh eh low num extend ke frame ka ch
    (fun _ hu => xh _ (inc _ hu)) top raw'
  obtain_dep ⟨X',Q',cq,sb,reader,live⟩ :=
    forward T m' U' e P dst cv elem push s code lt e₀ L₀ base e₁ L₁ other move
  exact ⟨Q',lo.recover_l Z hi tx th inc (tx _ kx) xh names read stock col cq sb reader live⟩

end YesMetaZFC.SetTheory.InnerModel
