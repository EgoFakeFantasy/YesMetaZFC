import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSize

/-! # 目标端只须保留一个真实的顺从截面

目标全谓词不必顺从；利用规范序的初段性，段内最小的完整记录
仍是整层最小记录。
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


theoremₛ dj_window_minimum_l {x}
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β Y L)
    (og : M.IsOrdinal γ) (seg : Ra_order_value_d A γ T D)
    (ty : M.mem T Y) (cut : Ra_cut_d V T E)
    (test : Dj_amen_min_d k E T D u a i s x) :
    Ra_sw_val_d k V Y L u a i s x := by
  have tr := (ra_order_coherence_l K og seg).1
  have init := ra_order_inside_l K og ob seg ord ty
  have same {r q} (rt : M.mem r T) : Ra_cut_d V r q ↔ Ra_cut_d E r q := by
    simp only [ra_cut_iff_l]
    refine forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun zr => ?_)
    exact (((ra_cut_iff_l.mp cut) z).trans (and_iff_right (tr r rt z zr))).symm
  obtain_dep ⟨w,wt,⟨v,vt,pack,part,ok⟩,least,val⟩ := test
  refine ⟨w,init.1 w wt,⟨v,fun r => init.1 _ (vt r),pack,(same (vt 1)).mpr part,ok⟩,?_,val⟩
  rintro z zw ⟨f,_,code,piece,yes⟩
  obtain ⟨zt,lt⟩ := (init.2 z w wt).mp zw
  have ft := Rt_tuple_d.members_l (k := 4) code tr zt
  exact least z zt lt ⟨f,ft,code,(same (ft 1)).mp piece,yes⟩

theoremₛ Spred_s0map_d.window_minimum_l {x E' T' D' u' a' i' s' x'}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (ee : Rd_entry_d E E' j) (tt : Rd_entry_d T T' j) (dd : Rd_entry_d D D' j)
    (uu : Rd_entry_d u u' j) (aa : Rd_entry_d a a' j) (ii : Rd_entry_d i i' j)
    (ss : Rd_entry_d s s' j) (xx : Rd_entry_d x x' j) :
    Dj_amen_min_d k E T D u a i s x ↔ Dj_amen_min_d k E' T' D' u' a' i' s' x' := by
  let φ : Formula 1 8 := dj_amen_min_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  let ρ (e t l w b n r z : M.Domain) : Env M 8 :=
    ⟨Fin.cases e (Fin.cases t (Fin.cases l (Fin.cases w
      (Fin.cases b (Fin.cases n (Fin.cases r (fun _ => z))))))),fun _ => e⟩
  have closed : φ.FreeClosed := dj_amen_min_m_freeClosed _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl
  have eq := f.base_l I k sx sy tx ty (p := φ) (dj_amen_min_delta_l ..) closed
    (ρ E T D u a i s x) (ρ E' T' D' u' a' i' s' x')
    (Fin.cases ee (Fin.cases tt (Fin.cases dd (Fin.cases uu
      (Fin.cases aa (Fin.cases ii (Fin.cases ss (fun _ => xx))))))))
  simp only [φ,dj_amen_min_sat_l k] at eq
  exact eq

end YesMetaZFC.SetTheory.InnerModel
