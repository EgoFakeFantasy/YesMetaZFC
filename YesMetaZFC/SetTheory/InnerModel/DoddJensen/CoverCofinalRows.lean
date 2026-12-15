import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalMap

/-! # 以任意有界关系式在真源层上构造两侧共同方阵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Dj_bounded_map_d.span_rows_l (h : Dj_bounded_map_d X Y q)
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    {n} (φ : Delta0BinarySchema n) {ρ σ : Env M n}
    (cor : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) q)
    (ab : Rd_entry_d A B q) :
    ∃ U V, Rd_entry_d U V q ∧ Dj_on_d A U (φ.denote ρ) ∧ Dj_on_d B V (φ.denote σ) := by
  have ax := (h.graph.bound_l ab).1
  obtain_dep ⟨P,px,prod⟩ := ja_prod_l k (ja_value_closed_l K oe lx).1 ax ax
  let e (i : Fin n) : Term (n+5) := .bound i.succ.succ.succ.succ.succ
  let ψ : Delta0UnarySchema (n+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,e]]
      Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.bind_l _))) }
  let ν := (ρ.push A).push A
  have read p : ψ.denote ν p ↔ ∃ x, M.mem x A ∧
      ∃ y, M.mem y A ∧ KPair_d M p x y ∧ φ.denote ρ x y := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,binary_pred_sat_l]
    rfl
  obtain_dep ⟨U,ux,sep⟩ := ja_separation_l Z oe lx px ψ ν
    (Fin.cases ax (Fin.cases ax (fun i => (h.graph.bound_l (cor i)).1)))
  obtain_dep ⟨V,_,uv⟩ := h.graph.2.1 U ux
  have law : Dj_on_d A U (φ.denote ρ) := by
    intro x xa y ya
    constructor
    · rintro ⟨p,tag,pu⟩
      obtain_dep ⟨_,_,_,_,pair,val⟩ := (read p).mp ((sep p).mp pu).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
      exact val
    · intro val
      obtain ⟨p,tag⟩ := I.total x y
      exact ⟨p,tag,(sep p).mpr ⟨(prod p).mpr ⟨x,xa,y,ya,tag⟩,
        (read p).mpr ⟨x,xa,y,ya,tag,val⟩⟩⟩
  exact ⟨U,V,uv,law,h.span_change_l Z φ cor ab uv law⟩

end YesMetaZFC.SetTheory.InnerModel
