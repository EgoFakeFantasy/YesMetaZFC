import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalSquare
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalSync

/-! # 以目标的一个见证界回收源层全部合成询问 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Dj_bounded_map_d.span_middle_l {P}
    (h : Dj_bounded_map_d X Y q) (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (cl : Rd_closed_d Y) (co : Ra_cofinal_d Y q) (sp : Dj_span_pair_d q P U)
    (sq : Dj_span_pair_d q Q V) (ab : Rd_entry_d A B q) (ty : M.mem T Y)
    (capture : ∀ x, M.mem x B → ∀ y, M.mem y B →
      (∃ z, M.mem z Y ∧ Rd_entry_d x z U ∧ Rd_entry_d z y V) →
        ∃ z, M.mem z T ∧ Rd_entry_d x z U ∧ Rd_entry_d z y V) :
    ∃ G L, Rd_entry_d G L q ∧
      Dj_on_d A G (fun x y => ∃ z, M.mem z X ∧ Rd_entry_d x z P ∧ Rd_entry_d z y Q) ∧
      Dj_on_d B L (fun x y => ∃ z, M.mem z Y ∧ Rd_entry_d x z U ∧ Rd_entry_d z y V) := by
  obtain_dep ⟨a,b,al,aa,bb,tb⟩ := h.span_square_l Z lx cl co ab ty
  obtain_dep ⟨r,r',rr,rp,ru⟩ := sp a b al
  obtain_dep ⟨s,s',ss,sq',sv⟩ := sq a b al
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
  obtain_dep ⟨G,L,gl,low,high⟩ := h.span_rows_l Z oe lx φ (ρ := ρ a r s) (σ := ρ b r' s')
    (Fin.cases al (Fin.cases rr (fun _ => ss))) ab
  have out : Dj_on_d B L (fun x y =>
      ∃ z, M.mem z Y ∧ Rd_entry_d x z U ∧ Rd_entry_d z y V) := by
    intro x xb y yb
    rw [high x xb y yb,read]
    constructor
    · rintro ⟨z,zb,xz,zy⟩
      exact ⟨z,h.target b (h.graph.bound_l al).2 z zb,(ru x (bb _ xb) z zb).mp xz,
        (sv z zb y (bb _ yb)).mp zy⟩
    · intro e
      obtain_dep ⟨z,zt,xz,zy⟩ := capture x xb y yb e
      have zb := tb z zt
      exact ⟨z,zb,(ru x (bb _ xb) z zb).mpr xz,(sv z zb y (bb _ yb)).mpr zy⟩
  refine ⟨G,L,gl,?_,out⟩
  intro x xa y ya
  constructor
  · intro e
    obtain_dep ⟨z,za,xz,zy⟩ := (read a r s x y).mp ((low x xa y ya).mp e)
    exact ⟨z,h.source a (h.graph.bound_l al).1 z za,(rp x (aa _ xa) z za).mp xz,
      (sq' z za y (aa _ ya)).mp zy⟩
  · rintro ⟨z,zx,xz,zy⟩
    have ax := h.source A (h.graph.bound_l ab).1
    obtain_dep ⟨x',_,xx⟩ := h.graph.2.1 x (ax _ xa)
    obtain_dep ⟨y',_,yy⟩ := h.graph.2.1 y (ax _ ya)
    obtain_dep ⟨z',zy',zz⟩ := h.graph.2.1 z zx
    have cx := (ja_value_closed_l K oe lx).1
    exact (h.span_entry_l Z xx yy gl).mpr
      ((out x' ((h.member_l xx ab).mp xa) y' ((h.member_l yy ab).mp ya)).mpr
        ⟨z',zy',(sp.span_eval_l Z h cx xx zz).mp xz,(sq.span_eval_l Z h cx zz yy).mp zy⟩)

end YesMetaZFC.SetTheory.InnerModel
