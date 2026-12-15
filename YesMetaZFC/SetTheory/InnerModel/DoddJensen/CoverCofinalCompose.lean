import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalBoolean
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalMiddle

/-! # 在小窗合成同步关系：解的域可以在窗口本身之外 -/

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


theoremₛ Dj_bounded_map_d.span_comp_l {t : Core.Domain}
    (h : Dj_bounded_map_d X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (ly : Ja_value_d S t.val Y) (cy : Dj_core_d k ω Y)
    (yf : M.MemberSubset Y F) (co : Ra_cofinal_d Y q)
    (rp : Dj_span_sync_d k ω q P) (rq : Dj_span_sync_d k ω q Q) :
    Rj_rel_d X (Dj_span_sync_d k ω q)
      (fun x y => ∃ z, M.mem z X ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q) := by
  obtain_dep ⟨U,cu,pu⟩ := rp
  obtain_dep ⟨V,cv,qv⟩ := rq
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ (a r s : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases r (fun _ => s)),fun _ => a⟩
  have read a r s x y : φ.denote (ρ a r s) x y ↔
      ∃ z, M.mem z a ∧ Rd_entry_d x z r ∧ Rd_entry_d z y s := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have run : ∀ a b, Rd_entry_d a b q → ∃ G L, Rd_entry_d G L q ∧
      Dj_on_d a G (φ.denote (ρ X P Q)) ∧ Dj_on_d b L (φ.denote (ρ Y U V)) := by
    intro a b ab
    obtain_dep ⟨T,ty,bound⟩ := dj_cofinal_span_l C hw reg wt part cs ly
      (yf b (h.graph.bound_l ab).2) cu cv
    have im := dj_core_inner_l Z ω
    have ot : M.IsOrdinal t.val := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := t)).mp reg.isCardinal.1
    obtain_dep ⟨G,L,gl,lo,hi⟩ := h.span_middle_l Z oe lx (ja_value_closed_l K ot ly).1
      co pu qv ab ty bound
    exact ⟨G,L,gl,fun x xa y ya => (lo x xa y ya).trans (read X P Q x y).symm,
      fun x xb y yb => (hi x xb y yb).trans (read Y U V x y).symm⟩
  exact (h.span_graph_l C hw cy φ (ρ X P Q) (ρ Y U V)
    (Fin.cases cy (Fin.cases cu (fun _ => cv))) run).congr_l (fun x _ y _ => read X P Q x y)

end YesMetaZFC.SetTheory.InnerModel
