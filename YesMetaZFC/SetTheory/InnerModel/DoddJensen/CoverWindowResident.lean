import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBack

/-! # 同基逆坍塌的可容纳性

允许逆层同高但逆谓词未定；在这种情形，必须有更高层同时容纳
逆载体与逆谓词，并把当前层内各集合的全部子集送回当前层。
这种备选项比预设相同高度即有完全相同的主码弱。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (k : M.Models KP) in
set_predicate Dj_window_resident_d / dj_window_resident_m (A Y V X U) in M using k, k.1 :=
  ⟪(esp_eq(X,Y) ∧ esp_eq(U,V)) ∨ ∃ β W, KP.ord0_sat_l(β) ∧ Ja_value_d(A,β,W) ∧
    X ∈ W ∧ U ∈ W ∧ ∀ t ∈ Y, ∀ z ∈ W, z ⊆ t → z ∈ Y⟫

variable (k : M.Models KP) in
set_predicate Dj_window_solid_d / dj_window_solid_m (ω A Y V) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ d S p, Spred_d(d,Y,V,S) ∧ p ∈ Y ∧ ∀ W, p ∈ W → A ∈ W → Dj_window_test_d(ω,d,Y,W) →
    ∀ X F B U, Formula.satisfies_isTransitive_iff(X) → Fn0_d(W,X,F) →
    (∀ x ∈ X, ∃ a, rd_entry0_sat_l(a,x,F)) →
    (∀ a b x y, rd_entry0_sat_l(a,x,F) → rd_entry0_sat_l(b,y,F) → (a ∈ b ↔ x ∈ y)) →
    rd_entry0_sat_l(A,B,F) → (∀ x, x ∈ U ↔ ∃ y ∈ V, rd_entry0_sat_l(y,x,F)) →
    esp_eq(B,A) → Dj_window_resident_d(A,Y,V,X,U)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Dj_window_solid_d.accept_l
    (sy : Spred_d I d Y V S) (h : Dj_window_solid_d k ω A Y V) :
    ∃ p, Dj_window_receipt_d k ω A Y V d p
      (fun X B U => B = A → Dj_window_resident_d A Y V X U) := by
  obtain_dep ⟨e,T,p,sy',pr⟩ := h
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy sy'
  exact ⟨p,pr⟩

theoremₛ dj_window_segment_l
    (og : M.IsOrdinal γ) (lx : Ja_value_d A γ X)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (sub : M.MemberSubset X Y) :
    X = Y ∨ M.mem X Y := by
  rcases KP.ordinal_trichotomy_l k og oa with e | lt | lt
  · exact .inl (ja_value_unique_l K (e ▸ lx) ly)
  · exact .inr (ja_value_mem_l K lt lx ly)
  · exact (KP.mem_irrefl_d k Y (sub Y (ja_value_mem_l K lt ly lx))).elim

theoremₛ dj_window_compare_l
    (og : M.IsOrdinal γ) (lx : Ja_value_d A γ X)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1) (aa : Rd_entry_d A A j) :
    M.MemberSubset X Y := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have ax := f.inject.1.input_mem_of_pairMember aa
  have ay := f.inject.1.output_mem_of_pairMember aa
  obtain_dep ⟨l,N,src⟩ := spred_exists_l I Z ⟨A,ax⟩ (tx A ax)
  obtain_dep ⟨e,T,dst⟩ := spred_exists_l I Z ⟨A,ay⟩ (ty A ay)
  have orig : Spred_s1_emb_d I X A Y A j :=
    ⟨l,N,e,T,src,dst,f.window_static_l Z sx sy tx ty aa src dst⟩
  exact ja_value_mono_l K (spred_sigma1_height_l I Z og oa lx ly orig) lx ly


end YesMetaZFC.SetTheory.InnerModel
