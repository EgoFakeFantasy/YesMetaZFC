import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowResident
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCeiling

/-! # 同层高图固定参数后，低逆谓词恰是原主码截断 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Ra_mc_d.window_from_self_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (hi : Spred_d I l H P C) (amen : Ra_closed_d P H)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y) (yh : M.MemberSubset Y H)
    (ht : Ra_height_d θ Y) (code : Ra_mc_d k ω l H θ p V) (vm : Ra_closed_d V Y)
    (og : M.IsOrdinal γ) (lx : Ja_value_d A γ X) (xy : M.MemberSubset X Y)
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (m : Spred_s1map_d I l C l C g hi.1 hi.1)
    (agree : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y g) (pp : Rd_entry_d p p g) :
    Dj_window_resident_d A Y V X U := by
  have ty := ja_value_trans_l K ly
  have read x (xx : M.mem x X) : M.mem x U ↔ M.mem x V := by
    obtain_dep ⟨y,yy,xy'⟩ := f.inject.1.2.2 x xx
    exact (f.pred_l k sx sy xy').trans
      (code.window_preserve_l Z hw ob lh hi amen ty yh ht m pp
        (agree _ _ xy') (xy _ xx) yy).symm
  rcases dj_window_segment_l Z og lx oa ly xy with eq | xy'
  · refine .inl ⟨eq,Z.1.eq_of_same_members U V ?_⟩
    exact fun x => ⟨fun hu => (read x (sx.2.1 x hu)).mp hu,
      fun hv => (read x (eq.symm ▸ sy.2.1 x hv)).mpr hv⟩
  have cut : Ra_cut_d V X U := ra_cut_iff_l.mpr fun x =>
    ⟨fun hu => ⟨sx.2.1 x hu,(read x (sx.2.1 x hu)).mp hu⟩,fun h => (read x h.1).mpr h.2⟩
  exact .inr ⟨α,Y,oa,ly,xy',vm.2 X xy' U cut,fun _ _ _ hy _ => hy⟩


end YesMetaZFC.SetTheory.InnerModel
