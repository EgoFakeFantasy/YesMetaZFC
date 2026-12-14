import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed

/-! # 关系编码的截小与逐点坍塌

截小的关系不必外延：例如，两个不同点的全部前驱都可能被删去。
只在保全了传递容器的那些点上断言坍塌值相同。极小反例取自模型内的
分离集，沿原关系使用内部良基性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z


theoremₛ dj_window_collapse_l {x i} (code : Wc_map_d τ R Y f)
    (edge : Rd_entry_d i x f) (tu : M.TransitiveSet U) (xu : M.mem x U)
    (sub : M.MemberSubset θ τ) (keep : ∀ a y, Rd_entry_d a y f → M.mem y U → M.mem a θ)
    (cut : ∀ a b, M.mem a θ → M.mem b θ → (Rd_entry_d a b S ↔ Rd_entry_d a b R))
    (local' : Wc_map_d θ S T g) : Rd_entry_d i x g := by
  classical
  obtainₛ D,bad := ⟪a ∈ τ | ∃ y ∈ U, rd_entry0_sat_l(a,y,f) ∧ ¬rd_entry0_sat_l(a,y,g)⟫ via₀ k
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨a,ad,min⟩ := code.well_founded_l k D (fun p h => ((bad p).mp h).1)
    ⟨i,(bad i).mpr ⟨(code.function.bound_l edge).1,x,xu,edge,fail⟩⟩
  obtain_dep ⟨_,y,yu,ay,miss⟩ := (bad a).mp ad
  have ah := keep a y ay yu
  obtain_dep ⟨v,_,av⟩ := local'.function.2.1 a ah
  have step b w (ba : Rd_entry_d b a R) (bw : Rd_entry_d b w f) :
      M.mem b θ ∧ Rd_entry_d b w g := by
    have bt := (code.function.bound_l bw).1
    have wy := (code.graph_l.2 a y ay).2.2 w |>.mpr ⟨b,bt,ba,bw⟩
    have wu := tu y yu w wy
    exact ⟨keep b w bw wu, Classical.byContradiction (fun no =>
      min b ((bad b).mpr ⟨bt,w,wu,bw,no⟩) ba)⟩
  have eq : y = v := by
    apply Z.1.eq_of_same_members
    intro w
    constructor
    · intro wy
      obtain_dep ⟨b,_,ba,bw⟩ := ((code.graph_l.2 a y ay).2.2 w).mp wy
      obtain ⟨bh,hit⟩ := step b w ba bw
      exact ((local'.graph_l.2 a v av).2.2 w).mpr ⟨b,bh,(cut b a bh ah).mpr ba,hit⟩
    · intro wv
      obtain_dep ⟨b,bh,ba,bw⟩ := ((local'.graph_l.2 a v av).2.2 w).mp wv
      obtain_dep ⟨z,_,bz⟩ := code.function.2.1 b (sub b bh)
      have br := (cut b a bh ah).mp ba
      have same := (fn0_function_l k local'.function).1.2 b z w (step b z br bz).2 bw
      exact ((code.graph_l.2 a y ay).2.2 w).mpr ⟨b,sub b bh,br,same ▸ bz⟩
  exact miss (eq.symm ▸ av)

theoremₛ dj_window_local_build_l {x i} (code : Wc_map_d τ R Y f)
    (edge : Rd_entry_d i x f) (tu : M.TransitiveSet U) (xu : M.mem x U)
    (oh : M.IsOrdinal θ) (sub : M.MemberSubset θ τ)
    (keep : ∀ a y, Rd_entry_d a y f → M.mem y U → M.mem a θ)
    (rel : M.IsSetRelationOn I S θ)
    (cut : ∀ a b, M.mem a θ → M.mem b θ → (Rd_entry_d a b S ↔ Rd_entry_d a b R)) :
    Ja_member_d S x := by
  let N := ja_model_l Z S
  let W := ja_model_zf_l Z S
  let e := (Subtype.val : N.Domain → M.Domain)
  have im := (ja_class_l Z S).inner_l
  let a : N.Domain := ⟨θ,ja_member_ordinal_l Z S oh⟩
  let s : N.Domain := ⟨S,ja_relation_self_l Z oh rel⟩
  have wf : Wf_rel_d θ S := by
    intro D dh ne
    obtain_dep ⟨b,bd,min⟩ := code.well_founded_l k D (fun t h => sub t (dh t h)) ne
    exact ⟨b,bd,fun t td tb => min t td ((cut t b (dh t td) (dh b bd)).mp tb)⟩
  have w' := image_wf_reflect_l e im.full (X := a) (R := s) wf
  obtain_dep ⟨T,g,local'⟩ := wc_map_exists_l W w'
  have raw := wc_image_l W.1 Z.1 e im.inj im.full local'
  have hit := dj_window_collapse_l Z code edge tu xu sub keep cut raw
  exact T.property.transitive_l Z (raw.function.bound_l hit).2

end YesMetaZFC.SetTheory.InnerModel
