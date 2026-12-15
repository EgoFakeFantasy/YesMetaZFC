import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalSync
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs

/-! # 小窗同步的外图：源只用分离，目标在真正的 K 中分离 -/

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
include C hw


omit hw in
private theoremₛ dj_span_collect_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (X : M.Domain) :
    ∃ U, Dj_on_d X U (φ.denote ρ) := by
  obtainₛ P, prod := ⟪X × X⟫ using I
  let e (i : Fin n) : Term (n+5) := .bound i.succ.succ.succ.succ.succ
  let ψ : UnarySchema (n+2) := ⟨closedₛ[by
      simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,e]]
    Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))⟩
  let ν := (ρ.push X).push X
  have read p : ψ.denote ν p ↔ ∃ x, M.mem x X ∧
      ∃ y, M.mem y X ∧ KPair_d M p x y ∧ φ.denote ρ x y := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,binary_pred_sat_l]
    rfl
  obtain_dep ⟨U,sep⟩ := ZF.separation_exists_d Z ψ ν P
  refine ⟨U,fun x xx y yx => ?_⟩
  constructor
  · rintro ⟨p,tag,pu⟩
    obtain_dep ⟨_,_,_,_,pair,val⟩ := (read p).mp ((sep p).mp pu).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
    exact val
  · intro val
    obtain ⟨p,tag⟩ := I.total x y
    exact ⟨p,tag,(sep p).mpr ⟨(prod p).mpr ⟨x,xx,y,yx,tag⟩,
      (read p).mpr ⟨x,xx,y,yx,tag,val⟩⟩⟩

theoremₛ Dj_bounded_map_d.span_graph_l (h : Dj_bounded_map_d X Y q)
    (cy : Dj_core_d k ω Y) {n} (φ : Delta0BinarySchema n) (ρ ν : Env M n)
    (par : ∀ i, Dj_core_d k ω (ν.bound i))
    (run : ∀ a b, Rd_entry_d a b q → ∃ U V, Rd_entry_d U V q ∧
      Dj_on_d a U (φ.denote ρ) ∧ Dj_on_d b V (φ.denote ν)) :
    Rj_rel_d X (Dj_span_sync_d k ω q) (φ.denote ρ) := by
  obtain_dep ⟨P,low⟩ := dj_span_collect_l C φ ρ X
  obtain_dep ⟨Q,cq,read⟩ := cy.relation_l Z hw cy φ ν par
  have high : Dj_on_d Y Q (φ.denote ν) := by
    intro x xy y yy
    constructor
    · rintro ⟨p,tag,pq⟩
      obtain_dep ⟨_,_,_,_,pair,val⟩ := (read p).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
      exact val
    · intro val
      obtain ⟨p,tag⟩ := I.total x y
      exact ⟨p,tag,(read p).mpr ⟨x,xy,y,yy,tag,val⟩⟩
  refine ⟨P,⟨Q,cq,?_⟩,low⟩
  intro a b ab
  obtain_dep ⟨U,V,uv,left,right⟩ := run a b ab
  have ax := h.source a (h.graph.bound_l ab).1
  have byy := h.target b (h.graph.bound_l ab).2
  exact ⟨U,V,uv,fun x xa y ya => (left x xa y ya).trans (low x (ax _ xa) y (ax _ ya)).symm,
    fun x xb y yb => (right x xb y yb).trans (high x (byy _ xb) y (byy _ yb)).symm⟩

end YesMetaZFC.SetTheory.InnerModel
