import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanClamp

/-! # 唯一原始低名与真正有效的上行编码同时成立的截面 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ dj_span_gates_l {G : M.Domain → Prop} (alg : Rj_algebra_d κ X G)
    (tr : M.TransitiveSet H) (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y) (top : Spred_d I d L Q W)
    (names : Dj_names_d k ω src top A F) (sub : M.MemberSubset X L) :
    ∃ z : M.Domain → M.Domain, Rj_expr_d X G z ∧
      (∀ x, M.mem x X → Dj_span_name_d H D (z x)) ∧
      (∀ x, M.mem x X → ∃ u, M.mem u A ∧ Rd_entry_d (z x) u D) ∧
      ∀ u, M.mem u A → ∃ x, M.mem x X ∧ Rd_entry_d (z x) u D := by
  let ok := fun t => Dj_span_name_d H D t ∧ ∃ u, M.mem u A ∧ Rd_entry_d t u D
  have reach : Rj_rel_d X G (fun t _ => ∃ u, M.mem u A ∧ Rd_entry_d t u D) := by
    apply board
    let l : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
    let r : Fin 1 → Fin 3 := fun _ => 0
    apply ((cell.rename_l l).conj_l (names.legal.rename_l r)).exists_l.iff_l
    intro x
    exact ⟨fun ⟨u,tu,ua⟩ => ⟨u.val,ua,tu⟩,
      fun ⟨u,ua,tu⟩ => ⟨⟨u,names.sub u ua⟩,tu,ua⟩⟩
  have project u (ua : M.mem u A) : ∃ t, M.mem t X ∧ ok t ∧ Rd_entry_d t u D := by
    obtain_dep ⟨t,tx,tu,uniq⟩ := all u (names.sub u ua)
    exact ⟨t,tx,⟨⟨u,names.sub u ua,tu,uniq⟩,u,ua,tu⟩,tu⟩
  obtain_dep ⟨u,ua,_⟩ := names.onto κ (sub κ alg.index)
  obtain ⟨t,tx,live,_⟩ := project u ua
  have low := (dj_span_name_l Z src alg tr board cell).and_l alg reach
  obtain ⟨z,run,valid,fix⟩ := alg.span_clamp_l Z (ok := ok) low ⟨t,tx,live⟩
  refine ⟨z,run,fun x xx => (valid x xx).1,fun x xx => (valid x xx).2,?_⟩
  intro v va
  obtain ⟨x,xx,xv,vv⟩ := project v va
  exact ⟨x,xx,by rw [fix x xx xv]; exact vv⟩

end YesMetaZFC.SetTheory.InnerModel
