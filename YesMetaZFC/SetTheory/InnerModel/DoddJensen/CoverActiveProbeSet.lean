import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePack
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStrictComparison

/-! # 首投影的低部探针

将活跃层内部的 Σ₁ 询问保留为同一条五槽读式，而不重新认定移位后的
公式码。严格初段在上层为元素时，探针在上层只需有界分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U α c V β z u a i s : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (h : M.Models KP) in
set_predicate Dj_cut_probe_d / dj_cut_probe_m (X U x u a i s) in M using h, h.1 :=
  ⟪∃ B ∈ X, ∃ D ∈ X, ∃ S ∈ X, ∃ W ∈ X,
    Ra_cut_d(U,B,D) ∧ Ra_swc_d(x,B,D,S,W,u,a,i,s)⟫

theoremₛ dj_cut_probe_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d U α X) (src : Spred_d I c X U V)
    (sub : M.MemberSubset β X) (query : Ra_s1_subset_d I ω c X β z) :
    ∃ u a i s, M.mem u X ∧ M.mem a X ∧ M.mem i X ∧ M.mem s X ∧
      ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,fs,ux,iw,read⟩ := query
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  refine ⟨u,a,i,s,ux,ax,ix,sx,?_⟩
  intro x
  rw [read x]
  refine and_congr_right fun xb => ?_
  rw [ja_s1_witness_cert_l Z hw oa lx src (fun _ _ => Iff.rfl) ha ax ux iw (sub x xb)]
  constructor
  · rintro ⟨B,D,S,W,h⟩
    exact ⟨B.val,B.property,D.val,D.property,S.val,S.property,W.val,W.property,h⟩
  rintro ⟨B,bx,D,dx,S,sx,W,wx,h⟩
  exact ⟨⟨B,bx⟩,⟨D,dx⟩,⟨S,sx⟩,⟨W,wx⟩,h⟩

theoremₛ Dj_initial_d.probe_mem_l {Y R}
    (ini : Dj_initial_d X U Y R) (xy : M.mem X Y) (bx : M.mem β X)
    (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (probe : ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s) :
    M.mem z Y := by
  obtain_dep ⟨_,b,_,ob,_,_,ly,cut⟩ := ini
  have uy := (ja_value_closed_l K ob ly).2 X xy U cut
  have sub := (ja_value_trans_l K ly) X xy
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
        (.conj (ra_cut_m (.bound 6) (.bound 3) (.bound 2))
          (ra_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
            (.bound 7) (.bound 8) (.bound 9) (.bound 10))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..))))) }
  let ρ : Env M 6 :=
    ⟨Fin.cases X (Fin.cases U (Fin.cases u (Fin.cases a (Fin.cases i (fun _ => s))))),fun _ => X⟩
  have test x : φ.denote ρ x ↔ Dj_cut_probe_d k X U x u a i s := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      ra_cut_sat_l,ra_swc_sat_l k]
    rfl
  obtain_dep ⟨D,hd,spec⟩ := ja_separation_l Z ob ly (sub β bx) φ ρ
    (Fin.cases xy (Fin.cases uy (Fin.cases (sub u ux) (Fin.cases (sub a ax)
      (Fin.cases (sub i ix) (fun _ => sub s sx))))))
  have eq : D = z := by
    apply Z.1.eq_of_same_members
    intro x
    rw [spec x,probe x,test x]
  exact eq ▸ hd

end YesMetaZFC.SetTheory.InnerModel
