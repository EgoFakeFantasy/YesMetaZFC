import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorRecover

/-! # 内部颜色条件经过一次主码下降

由同一长良基关系得到高层名表的真实坍塌。高低库存共享全部坐标，
且任意复合名表的实际行在跨层比较前已经在模型中合成。
forward 接口仅索取具体归约的一条共同读式及其目标域，
不假设下一层库存良基、全图初等或主码属于本层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A A' η L δ Y j β B b Q E γ C c P R G T F U V H m S e W D J :
  M.Domain}
variable (C₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C₀
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {low : Spred_d I b B Q E} {high : Spred_d I c C P R}
  {dst : Spred_d I e V S W}
local_alias "N" => smdl_structure_l I (R := R) high.1.2.1
local_alias "M₀" => smdl_structure_l I (R := E) low.1.2.1
local_alias "N₁" => smdl_structure_l I (R := W) dst.1.2.1


theoremₛ Dj_color_guard_d.descend_l (hw : M.IsOmega ω) (ke : M.mem κ η)
    (le : M.IsLimitOrdinal η) (ll : Ja_value_d A η L) (lim : M.IsLimitOrdinal κ)
    (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
    (ob : M.IsOrdinal β) (lb : Ja_value_d A β B) (kb : M.mem κ B)
    (ab : M.mem A B) (cb : Dj_core_d k ω B) (inc : M.MemberSubset L B)
    (oc : M.IsOrdinal γ) (lc : Ja_value_d A γ C) (kc : M.mem κ C)
    (ac : M.mem A C) (cc : Dj_core_d k ω C) (ca : Ra_closed_d P C)
    (rel : M.IsSetRelationOn I A κ) (ld : M.IsLimitOrdinal δ) (rs : Rd_entry_d A A' j)
    (wf : Dj_long_wf_d k ω κ j δ) (bc : M.MemberSubset B C)
    (g : Dj_names_d k ω low high D J) (idx : Dj_name_index_d k low κ D J)
    (read : Dj_query_d M₀ (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val J))
    (guard : Dj_color_guard_d k ω κ A L δ j c C P)
    (forward : ∀ V m S e W, ∀ out : Spred_d I e V S W, Dj_core_d k ω S →
      Spred_s1map_d I c R e W m high.1 out.1 → Dj_table_push_d k high out m →
      Dj_bounded_map_d C V m → Rd_entry_d A A' m → Ra_level_d A' V →
      ∀ a R₀, ∀ base : Spred_d I a C A R₀, ∀ a' R₁, ∀ next : Spred_d I a' V A' R₁,
        Spred_s1map_d I a R₀ a' R₁ m base.1 next.1 →
        ∃ B' Q', Dj_core_d k ω Q' ∧ M.MemberSubset Q' B' ∧ Dj_color_read_d k high out m Q B' Q' ∧
          (B = C ∧ B' = V ∨ Rd_entry_d B B' m)) :
    Dj_color_guard_d k ω κ A L δ j b B Q := by
  intro G input T F raw
  have tb := ja_value_trans_l K lb
  have tc := ja_value_trans_l K lc
  obtain_dep ⟨m,lo⟩ := input.table_l Z (hs := low) hw ke le ll lim s kd ob lb kb ab cb raw
  obtain_dep ⟨U,stock⟩ := dj_named_pool_l Z (ω := ω) (κ := κ) (D := D) (F := J) (C := C) (G := G)
  have top := input.through_l Z hw cb g stock ke le ll ob lb oc lc ca cc kb kc idx
  obtain_dep ⟨V,H,raw'⟩ := wf.program_raw_l C₀ hw cc tc kc (G := U)
    (fun h hu => ⟨((stock h).mp hu).1,((stock h).mp hu).2.1⟩)
  obtain_dep ⟨m',S,e,W,out,hi,cs,col,elem,push,bound,_,image,_,lev,a,R₀,base,a',R₁,next,move,_⟩ :=
    guard.active_l Z (hs := high) hw ke le ll lim s kd oc lc kc ac cc raw' rel ld rs
      (fun _ xl => bc _ (inc _ xl)) top
  obtain_dep ⟨B',Q',cq,sb,reader,live⟩ :=
    forward V m' S e W out cs elem push bound image lev a R₀ base a' R₁ next move
  exact ⟨Q',lo.recover_l Z hi tb tc inc (tb _ kb) bc g read stock col cq sb reader live⟩

end YesMetaZFC.SetTheory.InnerModel
