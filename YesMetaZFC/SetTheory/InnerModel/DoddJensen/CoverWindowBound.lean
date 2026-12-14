import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPreimage

/-! # 从小种子像得到整个 η 像的 K 小包络

源头只须 η 包含于实际生成壳，不要求该壳等于整层。
目标谓词不假设顺从，给出的大小界是在背景模型中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

theoremₛ Ra_sw_hull_d.window_envelope_l {b l N e P G}
    (inf : M.IsInfiniteCardinal I ω μ) (cb : Dj_core_d k ω B) (cv : Dj_core_d k ω V)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (op : M.IsOrdinal β) (ol : Ra_order_value_d A β X L)
    (src : Spred_d I l X A N) (dst : Spred_d I e Y B P)
    (base : Spred_s0map_d I l N e P j src.1 dst.1)
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1) (amen : Ra_closed_d U X)
    (h : Ra_sw_hull_d k ω U X L G H) (reach : M.MemberSubset η H)
    (ct : Dj_core_d k ω T) (sub : M.MemberSubset T Y) (sm : M.CardinalLessOrEqual I T μ)
    (seed : ∀ x, M.mem x G → ∀ y, Rd_entry_d x y j → M.mem y T) :
    ∃ W, Dj_core_d k ω W ∧ M.CardinalLessOrEqual I W μ ∧ M.MemberSubset W Y ∧
      ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → M.mem y W := by
  obtain_dep ⟨r,D,W,orr,ord,cw,small,hull⟩ :=
    dj_window_small_l C hw inf cb cv ob ly ct sub sm
  obtainₛ Z',get := ⟪x ∈ X | ∃ y ∈ W, rd_entry0_sat_l(x,y,j)⟫
  have fn := f.inject.1
  have pre x : M.mem x Z' ↔ ∃ y, M.mem y W ∧ Rd_entry_d x y j :=
    (get x).trans ⟨And.right,fun hx => hx.elim fun y hy =>
      ⟨fn.input_mem_of_pairMember hy.2,y,hy⟩⟩
  have cover : M.MemberSubset G Z' := by
    intro x xg
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x (h.2.1.1 x (h.1 x xg))
    exact (pre x).mpr ⟨y,hull.1 y (seed x xg y xy),xy⟩
  have back := hull.2.1.window_preimage_l Z hw oa lx ob ly op ol orr ord src dst
    base sx sy f amen pre
  refine ⟨W,cw,small,hull.2.1.1,?_⟩
  intro x xe y xy
  obtain_dep ⟨z,zw,xz⟩ := (pre x).mp (h.2.2 Z' cover back x (reach x xe))
  exact fn.1.2 x z y xz xy ▸ zw

end YesMetaZFC.SetTheory.InnerModel
