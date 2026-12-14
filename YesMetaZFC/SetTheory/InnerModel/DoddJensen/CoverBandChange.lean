import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandPool

/-! # Σ₁ 程序在不同内域间的重标

与同域 amen_reindex_l 不同，前后支撑及其代表库均可不同。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G L : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {s t U f p : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X) (rx : M.mem R X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw oa lx src amen rx

theoremₛ Dj_sigma_pool_d.band_change_l (pool : Dj_sigma_pool_d k ω s c X G)
    (new : Dj_sigma_pool_d k ω t c X U) (sub : M.MemberSubset s X) (top : M.MemberSubset t X)
    (px : M.mem p X) (fp : Fn0_d t s p) (fg : M.mem f G) :
    ∃ g, M.mem g U ∧ Cp0_d t s X p f g := by
  obtain ⟨Q,q,read⟩ := pool.amen_query_l Z hw oa lx src amen fg
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have d : φ.IsDelta0 := rd_entry0_delta_l ..
  have c : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Fin 3 → Fin 3 ⊕ B :=
    Fin.cases (.inl 2) (Fin.cases (.inl 0) (fun _ => .inr ⟨p,px⟩))
  have test : Dj_query_d N (n := 3) (fun v => Rd_entry_d (v 2).val (v 0).val p) :=
    ((dj_amen_pure_l Z lx src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  let t : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 1)
  let P (x y : B) := ∃ z : B, Rd_entry_d x.val z.val p ∧ Q (Fin.cases z (fun _ => y))
  have pred : Dj_query_d N (n := 2) (fun v => P (v 1) (v 0)) := by
    refine (test.conj_l (q.rename_l t)).exists_l.iff_l fun v => exists_congr fun z => ?_
    exact and_congr Iff.rfl (Iff.of_eq (congrArg Q (funext (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨g,gg,sel⟩ := new.amen_witness_l Z hw oa lx src amen rx top (P := P) pred (by
    intro x hx
    obtain_dep ⟨r,rk,xr⟩ := fp.2.1 x.val hx
    obtain_dep ⟨y,yx,ry⟩ := ((pool f).mp fg).1.2.1 r rk
    exact ⟨⟨y,yx⟩,⟨r,sub _ rk⟩,xr,(read _ rk).mpr ry⟩)
  have fn := ((new g).mp gg).1
  refine ⟨g,gg,fn,fun i ik => ?_⟩
  obtain_dep ⟨y,yx,iy⟩ := fn.2.1 i ik
  obtain_dep ⟨z,iz,tz⟩ := sel ⟨i,top i ik⟩ ⟨y,yx⟩ iy
  have zk := (fp.bound_l iz).2
  exact ⟨z.val,zk,y,yx,iz,(read _ zk).mp tz,iy⟩

end YesMetaZFC.SetTheory.InnerModel
