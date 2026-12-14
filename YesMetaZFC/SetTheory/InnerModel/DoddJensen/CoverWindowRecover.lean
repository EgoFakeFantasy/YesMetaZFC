import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingPredicate

/-! # 沿同一次壳反射全高度编码

图 j 只需为指定的 Jensen 层公式保真；传递载体的坍塌证书本身为有界式。
载体及两个选定点在原像的相对构造并类中，不宣称它们已在低部 E 内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw


theoremₛ Lr_map_d.window_recover_l {T' f'}
    (h : Lr_map_d k ω B j Φ)
    (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (oe : M.IsOrdinal η)
    (image : Rd_entry_d η τ j) (p : Rd_entry_d E F j) (rs : Rd_entry_d R S j)
    (tt : Rd_entry_d T T' j) (ff : Rd_entry_d f f' j)
    (xy : Rd_entry_d X Y j) (uv : Rd_entry_d U V j)
    (rel : M.IsSetRelationOn I S τ) (lf : Ja_value_d S τ F)
    (code : Wc_map_d τ S T' f') (yt : M.mem Y T') (vt : M.mem V T') :
    M.IsSetRelationOn I R η ∧ Ja_value_d R η E ∧ Wc_map_d η R T f ∧
      Ja_member_d R X ∧ Ja_member_d R U := by
  let ψ := wc_map_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,d].get i, fun _ => a⟩
  have test a b c d : Formula.satisfies (ρ a b c d) ψ ↔ Wc_map_d a b c d := wc_map_sat_l Z.1 ..
  have eq := h.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ]) (wc_map_delta_l ..)
    (ρ η R T f) (ρ τ S T' f') (Fin.cases image (Fin.cases rs (Fin.cases tt (Fin.cases ff (fun i => i.elim0)))))
  have raw := (test η R T f).mp (eq.mpr ((test τ S T' f').mpr code))
  let φ := Formula.forallMem (.bound 1 : Term 2) (Formula.existsMem (.bound 1)
    (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let σ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have sat a b : Formula.satisfies (σ a b) φ ↔
      ∀ z, M.mem z b → ∃ i, M.mem i a ∧ ∃ u, M.mem u a ∧ KPair_d M z i u := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  have pair := (sat η R).mp ((h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (σ η R) (σ τ S) (Fin.cases image (fun _ => rs))).mpr ((sat τ S).mpr (by
      intro z zs
      obtain_dep ⟨i,u,iu⟩ := rel.1 z zs
      obtain ⟨it,ut⟩ := rel.2 i u ⟨z,iu,zs⟩
      exact ⟨i,it,u,ut,iu⟩)))
  have bound : M.IsSetRelationOn I R η := by
    constructor
    · intro z zr
      obtain_dep ⟨i,_,u,_,iu⟩ := pair z zr
      exact ⟨i,u,iu⟩
    · rintro i u ⟨z,iu,zr⟩
      obtain_dep ⟨a,ae,b,be,ab⟩ := pair z zr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M iu ab
      exact ⟨ae,be⟩
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K R η
  obtain_dep ⟨G,lg,tg⟩ := lr_moving_map_l Z hw read rs h image ll
  have same : L = E := h.inj_l lg ((ja_value_unique_l K lf tg) ▸ p)
  let N := ja_model_l Z R
  have im := (ja_class_l Z R).inner_l
  obtain_dep ⟨D,dt⟩ := wc_recover_l (ja_model_zf_l Z R) Z
    (Subtype.val : N.Domain → M.Domain) im.inj im.full
    (a := ⟨η,ja_member_ordinal_l Z R oe⟩) (R := ⟨R,ja_relation_self_l Z oe bound⟩) raw
  have inside : Ja_member_d R T := dt ▸ D.property
  exact ⟨bound,same ▸ ll,raw,inside.transitive_l Z ((h.mem_l Z hw xy tt).mpr yt),
    inside.transitive_l Z ((h.mem_l Z hw uv tt).mpr vt)⟩

end YesMetaZFC.SetTheory.InnerModel
