import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStack

/-! # 同一基谓词上的模型内主码迭代

用缺失指标集合的 ∈-极小元，不以外部有限归纳替代模型内的层数。
各步只要求较早指标给出的真实主码，不要求高度严格下降。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (k : M.Models KP) in
set_predicate Dj_window_stack_d / dj_window_stack_m (B ν T g) in M using k, k.1 :=
  ⟪∀ i ∈ T, ∀ Q, rd_entry0_sat_l(i,Q,g) → esp_eq(Q,B) ∨
    ∃ t U α X u a j s, t ∈ i ∧ t ∈ T ∧ rd_entry0_sat_l(t,U,g) ∧
    α ∈ ν ∧ Ja_value_d(B,α,X) ∧ u ∈ X ∧ a ∈ X ∧ j ∈ X ∧ s ∈ X ∧
    ∀ z, z ∈ Q ↔ z ∈ X ∧ Dj_cut_probe_d(X,U,z,u,a,j,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ dj_window_stack_l
    (hw : M.IsOmega ω) (onv : M.IsOrdinal ν)
    (dep : ∀ i, M.mem i T → ∀ Q, Rd_entry_d i Q g → Q = B ∨
      ∃ t U α X c R θ p β Y d S, M.mem t i ∧ M.mem t T ∧ Rd_entry_d t U g ∧
        M.mem α ν ∧ Ja_value_d B α X ∧ Spred_d I c X U R ∧ Ra_closed_d U X ∧
        M.mem p X ∧ Ra_r1_d k ω B α c X θ p β Y Q d S) :
    Dj_window_stack_d k B ν T g := by
  intro i it Q iq
  rcases dep i it Q iq with eq |
    ⟨t,U,α,X,c,R,θ,p,β,Y,d,S,ti,tt,tu,an,lx,sx,amen,px,h⟩
  · exact .inl eq
  obtain_dep ⟨u,a,j,s,ux,ax,jx,ss,probe⟩ := h.window_read_l Z hw (onv.mem an) lx sx amen px
  exact .inr ⟨t,U,α,X,u,a,j,s,ti,tt,tu,an,lx,ux,ax,jx,ss,probe⟩

theoremₛ Dj_window_stack_d.inside_l
    (h : Dj_window_stack_d k B ν T g)
    (oe : M.IsOrdinal η) (le : Ja_value_d B η E)
    (be : M.mem B E) (sub : M.MemberSubset ν η) :
    ∀ i, M.mem i T → ∀ Q, Rd_entry_d i Q g → M.mem Q E := by
  obtainₛ D,read := ⟪i ∈ T | ∃ Q, rd_entry0_sat_l(i,Q,g) ∧ Q ∉ E⟫
  intro i it Q iq
  apply Classical.byContradiction
  intro miss
  have bad := (read i).mpr ⟨it,Q,iq,miss⟩
  obtain_dep ⟨v,vd,least⟩ := KP.mem_minimal_exists_d k ⟨i,bad⟩
  obtain_dep ⟨vt,P,vp,mp⟩ := (read v).mp vd
  rcases h v vt P vp with eq | ⟨t,U,α,X,u,a,j,s,tv,tt,tu,an,lx,ux,ax,jx,ss,probe⟩
  · exact mp (eq.symm ▸ be)
  have ue : M.mem U E := Classical.byContradiction fun no =>
    least t ((read t).mpr ⟨tt,U,tu,no⟩) tv
  have xe := ja_value_mem_l K (sub α an) lx le
  exact mp (dj_window_inside_l Z oe le xe ue xe ux ax jx ss probe)

theoremₛ Dj_window_stack_d.relative_l
    (h : Dj_window_stack_d k B ν T g) (onv : M.IsOrdinal ν)
    (hb : Ja_member_d B B) :
    ∀ i, M.mem i T → ∀ Q, Rd_entry_d i Q g → Ja_member_d B Q := by
  obtain_dep ⟨η,E,oe,le,be⟩ := hb
  obtain_dep ⟨m,om,sm⟩ := KP.ordinal_successor_l k onv
  obtain_dep ⟨F,lf⟩ := ja_value_exists_l K B m
  rcases KP.ordinal_trichotomy_l k oe om with e | low | high
  · have sub : M.MemberSubset ν η := by
      rw [e]
      exact om.transitive ν sm.predecessor_mem
    exact fun i it Q iq => ⟨η,E,oe,le,h.inside_l Z oe le be sub i it Q iq⟩
  · have bf := ja_value_mono_l K (om.transitive η low) le lf B be
    exact fun i it Q iq => ⟨m,F,om,lf,h.inside_l Z om lf bf
      (om.transitive ν sm.predecessor_mem) i it Q iq⟩
  exact fun i it Q iq => ⟨η,E,oe,le,h.inside_l Z oe le be
    (oe.transitive ν (oe.transitive m high ν sm.predecessor_mem)) i it Q iq⟩

end YesMetaZFC.SetTheory.InnerModel
