import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoordinates
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapGeneration

/-! # 不同内序数支撑的共同细化

先在 Jη[A] 中将内坐标对重新编到一个较大的极限序数，再在框架源 E
而不是 Jη[A] 里同时提升两张外索引表。两条投影仍属于内层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ dj_band_clamp_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ux : M.mem u X) (sx : M.mem s X) (sn : ∃ y, M.mem y s)
    (px : M.mem p X) (fp : Fn0_d u u p) :
    ∃ q, M.mem q X ∧ Fn0_d u s q ∧ ∀ x y, Rd_entry_d x y p → M.mem y s → Rd_entry_d x y q := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => p),fun _ => p⟩
  have read y x : φ.denote ρ y x ↔ ∀ z, M.mem z s → Rd_entry_d x z p → z = y := by
    simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨q,qx,fq,sel⟩ := ja_uniform_l Z oa lx ux sx φ ρ (Fin.cases sx (fun _ => px)) (by
    intro x xu
    obtain_dep ⟨y,yu,xy⟩ := fp.2.1 x xu
    by_cases ys : M.mem y s
    · exact ⟨y,ys,(read y x).mpr (fun z _ xz => fp.2.2 x xu z (fp.bound_l xz).2 y yu xz xy)⟩
    obtain_dep ⟨r,rs⟩ := sn
    exact ⟨r,rs,(read r x).mpr (fun z zs xz =>
      (ys ((fp.2.2 x xu z (fp.bound_l xz).2 y yu xz xy) ▸ zs)).elim)⟩)
  refine ⟨q,qx,fq,fun x y xy ys => ?_⟩
  obtain_dep ⟨v,_,xv⟩ := fq.2.1 x (fp.bound_l xy).1
  exact ((read v x).mp (sel x v xv) y ys xy).symm ▸ xv

theoremₛ dj_band_pair_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η)
    (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
    (se : M.mem s η) (te : M.mem t η) (sn : ∃ y, M.mem y s) (tn : ∃ y, M.mem y t) :
    ∃ u p q, M.mem u η ∧ M.mem p X ∧ M.mem q X ∧ Fn0_d u s p ∧ Fn0_d u t q ∧
      ∀ i, M.mem i s → ∀ v, M.mem v t → ∃ z, M.mem z u ∧ Rd_entry_d z i p ∧ Rd_entry_d z v q := by
  have high : ∃ w, M.mem w η ∧ M.IsLimitOrdinal w ∧ M.mem s w ∧ M.mem t w := by
    rcases KP.ordinal_trichotomy_l k (lim.1.mem se) (lim.1.mem te) with eq | st | ts
    · obtain_dep ⟨w,we,lw,sw⟩ := ja_inner_limit_l Z lim lx ht se
      exact ⟨w,we,lw,sw,eq ▸ sw⟩
    · obtain_dep ⟨w,we,lw,tw⟩ := ja_inner_limit_l Z lim lx ht te
      exact ⟨w,we,lw,lw.1.transitive t tw s st,tw⟩
    · obtain_dep ⟨w,we,lw,sw⟩ := ja_inner_limit_l Z lim lx ht se
      exact ⟨w,we,lw,sw,lw.1.transitive s sw t ts⟩
  obtain_dep ⟨w,we,lw,sw,tw⟩ := high
  have sub := ja_value_ordinals_l K lim.1 lx
  obtain_dep ⟨p,q,px,qx,fp,fq,onto⟩ := ja_coordinates_l Z hw lim.1 lx lw (sub w we)
  obtain_dep ⟨r,rx,fr,pr⟩ := dj_band_clamp_l Z lim.1 lx (sub w we) (sub s se) sn px fp
  obtain_dep ⟨v,vx,fv,qv⟩ := dj_band_clamp_l Z lim.1 lx (sub w we) (sub t te) tn qx fq
  refine ⟨w,r,v,we,rx,vx,fr,fv,fun i is j jt => ?_⟩
  obtain_dep ⟨z,zw,zi,zj⟩ := onto i (lw.1.transitive s sw i is) j (lw.1.transitive t tw j jt)
  exact ⟨z,zw,pr z i zi is,qv z j zj jt⟩

end YesMetaZFC.SetTheory.InnerModel
