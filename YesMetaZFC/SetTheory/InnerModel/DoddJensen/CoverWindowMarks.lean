import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameTransport

/-! # 固定外式的有限静参只需一个层内标记

这里只打包一个已给公式的实际槽；不把模型的任意内部有限列当成
外部标准列。任意见证图只要命中这个标记，就命中各原参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_mark_l (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (ne : ∃ y, M.mem y Y) {n} (v : Fin n → {y // M.mem y Y}) :
    ∃ p, M.mem p Y ∧ ∀ (D : M.Domain → Prop), D p →
      (∀ {x y z}, D x → KPair_d M x y z → D y ∧ D z) →
      ∀ i, D (v i).val := by
  induction n with
  | zero =>
    obtain_dep ⟨p,py⟩ := ne
    exact ⟨p,py,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨p,py,mark⟩ := ih (fun i => v i.succ)
    obtain_dep ⟨q,tag⟩ := I.total (v 0).val p
    have qy := (ja_value_closed_l K oa ly).1 .opair _ _ _
      (v 0).property py py q (rd_opair_value_l Z.1 tag)
    refine ⟨q,qy,?_⟩
    intro D dq cut
    obtain ⟨dv,dp⟩ := cut dq tag
    exact Fin.cases dv (mark D dp cut)

theoremₛ Spred_s1map_d.window_split_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    {x y z} (h : ∃ a, Rd_entry_d a x j) (tag : KPair_d M x y z) :
    (∃ a, Rd_entry_d a y j) ∧ ∃ a, Rd_entry_d a z j := by
  obtain_dep ⟨a,ax⟩ := h
  obtain_dep ⟨b,e,by',ez,_⟩ := (f.s0_l I).kpair_preimage_l k sx sy tx ty ax tag
  exact ⟨⟨b,by'⟩,e,ez⟩

end YesMetaZFC.SetTheory.InnerModel
