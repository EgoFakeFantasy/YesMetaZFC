import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalAnswers

/-! # 多值低名图在整个标签域上的内在函数化 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (e : Extensional M) in
private set_predicate Dj_span_pick_d / dj_span_pick_m (H D t u) in M using e :=
  ⟪u ∈ H ∧ (Dj_span_name_d(H,D,t) → rd_entry0_sat_l(t,u,D)) ∧
    (¬ Dj_span_name_d(H,D,t) → esp_eq(u,t))⟫

theoremₛ dj_span_total_l (sub : M.MemberSubset X H)
    (all : ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
      ∀ u, M.mem u H → Rd_entry_d t u D → u = y) :
    ∃ f, Fn0_d X H f ∧ ∃ π : M.Domain → M.Domain,
      (∀ t, M.mem t X → Rd_entry_d t (π t) f) ∧
      (∀ y, M.mem y H → ∃ t, M.mem t X ∧ π t = y) ∧
      (∀ t, M.mem t X → Dj_span_name_d H D t →
        ∀ u, M.mem u H → (Rd_entry_d t u D ↔ π t = u)) ∧
      ∀ t, M.mem t X → ¬ Dj_span_name_d H D t → π t = t := by
  obtainₛ f, fn, read := ⟪t ∈ X ↦ u ∈ H | Dj_span_pick_d(H,D,t,u)⟫ using I
  case bound => exact fun _ _ _ e => e.1
  case total =>
    intro t tx
    by_cases good : Dj_span_name_d H D t
    · have saved := good
      obtain_dep ⟨u,uh,tu,_⟩ := saved
      exact ⟨u,uh,fun _ => tu,fun e => (e good).elim⟩
    · exact ⟨t,sub t tx,fun e => (good e).elim,fun _ => rfl⟩
  case unique =>
    rintro t _ u v ⟨uh,tu,bu⟩ ⟨vh,tv,bv⟩
    by_cases good : Dj_span_name_d H D t
    · have saved := good
      obtain_dep ⟨_,_,_,unique⟩ := saved
      exact (unique u uh (tu good)).trans (unique v vh (tv good)).symm
    · exact (bu good).trans (bv good).symm
  have fn' := fn0_of_function_l k fn
  obtain_dep ⟨π,val⟩ := rj_eval_l fn'
  refine ⟨f,fn',π,val,?_,?_,fun t tx bad => ((read _ _).mp (val t tx)).2.2.2 bad⟩
  · intro y yh
    obtain_dep ⟨t,tx,ty,uniq⟩ := all y yh
    exact ⟨t,tx,fn.1.2 t _ _ (val t tx) ((read t y).mpr
      ⟨tx,yh,fun _ => ty,fun e => (e ⟨y,yh,ty,uniq⟩).elim⟩)⟩
  · intro t tx good u uh
    have saved := good
    obtain_dep ⟨_,_,_,uniq⟩ := saved
    obtain_dep ⟨_,ph,ok,_⟩ := (read t _).mp (val t tx)
    exact ⟨fun tu => (uniq _ ph (ok good)).trans (uniq u uh tu).symm,fun e => e ▸ ok good⟩

end YesMetaZFC.SetTheory.InnerModel
