import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRelative
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaProgram

/-! # 外置活跃谓词上的内码 Σ₁ 迹仍在原 Jensen 并类中

用四个有界见证验证同一程序。不给模型的 ω 附加外部标准性，
也不要求整个活跃谓词是载体的元素。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {R ω X U α c V β Y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ja_member_d.activated_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d U α X) (src : Spred_d I c X U V)
    (hx : Ja_member_d R X) (hu : Ja_member_d R U) (hb : Ja_member_d R β)
    (sub : M.MemberSubset β X) (query : Ra_s1_subset_d I ω c X β Y) :
    Ja_member_d R Y := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,fs,ux,iw,read⟩ := query
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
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
  have test x : φ.denote ρ x ↔ ∃ B, M.mem B X ∧ ∃ D, M.mem D X ∧
      ∃ S, M.mem S X ∧ ∃ W, M.mem W X ∧
        Ra_cut_d U B D ∧ Ra_swc_d k x B D S W u a i s := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      ra_cut_sat_l,ra_swc_sat_l k]
    rfl
  obtain_dep ⟨D,hd,spec⟩ := ja_member_separation_l Z hb φ ρ
    (Fin.cases hx (Fin.cases hu (Fin.cases (hx.transitive_l Z ux)
      (Fin.cases (hx.transitive_l Z ax) (Fin.cases (hx.transitive_l Z ix)
        (fun _ => hx.transitive_l Z sx))))))
  have eq : D = Y := by
    apply Z.1.eq_of_same_members
    intro x
    rw [spec x,read x]
    refine and_congr_right fun xb => ?_
    rw [test x,ja_s1_witness_cert_l Z hw oa lx src (fun _ _ => Iff.rfl) ha ax ux iw (sub x xb)]
    constructor
    · rintro ⟨B,bx,D,dx,S,sx,W,wx,h⟩
      exact ⟨⟨B,bx⟩,⟨D,dx⟩,⟨S,sx⟩,⟨W,wx⟩,h⟩
    rintro ⟨B,D,S,W,h⟩
    exact ⟨B.val,B.property,D.val,D.property,S.val,S.property,W.val,W.property,h⟩
  exact eq ▸ hd

end YesMetaZFC.SetTheory.InnerModel
