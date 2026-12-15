import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalGraph

/-! # 有界公式与逐对布尔变换的同步图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw


theoremₛ Dj_bounded_map_d.span_formula_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (cy : Dj_core_d k ω Y) (dx : M.mem d X) {φ : Formula 1 3}
    (dp : φ.IsDelta0) (cp : φ.FreeClosed)
    (P : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ P (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (P d) := by
  obtain_dep ⟨v,vy,dv⟩ := h.graph.2.1 d dx
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ[cp] φ
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact dp }
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have run := h.span_graph_l C hw cy ψ (ρ d) (ρ v)
    (fun _ => cy.transitive_l Z vy) (fun _ _ ab =>
      h.span_rows_l Z oe lx ψ (ρ := ρ d) (σ := ρ v) (fun _ => dv) ab)
  apply run.congr_l
  intro x _ y _
  simp only [ψ,schema_read]
  exact read (((ρ d).push x).push y)

theoremₛ Dj_bounded_map_d.span_point_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (cy : Dj_core_d k ω Y) (rp : Dj_span_sync_d k ω q P)
    (rq : Dj_span_sync_d k ω q Q) (φ : Delta0BinarySchema 2)
    (F : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ (ρ : Env M 2) x y, φ.denote ρ x y ↔ F (ρ.bound 0) (ρ.bound 1) x y)
    (congr : ∀ x y U V W T, (Rd_entry_d x y U ↔ Rd_entry_d x y W) →
      (Rd_entry_d y x U ↔ Rd_entry_d y x W) → (Rd_entry_d x y V ↔ Rd_entry_d x y T) →
      (F U V x y ↔ F W T x y)) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (F P Q) := by
  obtain_dep ⟨G,cg,pg⟩ := rp
  obtain_dep ⟨L,cl,ql⟩ := rq
  let ρ (r s : M.Domain) : Env M 2 := ⟨Fin.cases r (fun _ => s),fun _ => r⟩
  have run : ∀ a b, Rd_entry_d a b q → ∃ U V, Rd_entry_d U V q ∧
      Dj_on_d a U (φ.denote (ρ P Q)) ∧ Dj_on_d b V (φ.denote (ρ G L)) := by
    intro a b ab
    obtain_dep ⟨u,v,uv,up,vg⟩ := pg a b ab
    obtain_dep ⟨w,t,wt,wq,tl⟩ := ql a b ab
    obtain_dep ⟨A,B,f,lo,hi⟩ := h.span_rows_l Z oe lx φ
      (ρ := ρ u w) (σ := ρ v t) (Fin.cases uv (fun _ => wt)) ab
    refine ⟨A,B,f,fun x xa y ya => ?_,fun x xb y yb => ?_⟩
    · exact (lo x xa y ya).trans ((read _ x y).trans
        ((congr x y u w P Q (up x xa y ya) (up y ya x xa) (wq x xa y ya)).trans
          (read (ρ P Q) x y).symm))
    · exact (hi x xb y yb).trans ((read _ x y).trans
        ((congr x y v t G L (vg x xb y yb) (vg y yb x xb) (tl x xb y yb)).trans
          (read (ρ G L) x y).symm))
  exact (h.span_graph_l C hw cy φ (ρ P Q) (ρ G L) (Fin.cases cg (fun _ => cl)) run).congr_l
    (fun x _ y _ => read (ρ P Q) x y)

end YesMetaZFC.SetTheory.InnerModel
