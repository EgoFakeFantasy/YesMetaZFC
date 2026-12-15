import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanLanes

/-! # 复合名字的旧域相等图，不要求上层语法下居 -/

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


theoremₛ dj_span_fill_l {G : M.Domain → Prop} (alg : Rj_algebra_d κ X G)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (top : Spred_d I d L Q W)
    (names : Dj_names_d k ω src top A F)
    (native : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val F))
    (z π : M.Domain → M.Domain)
    (run : Rj_expr_d X G z)
    (fwd : ∀ x, M.mem x X → Dj_span_name_d H D (z x))
    (lane : ∀ x, M.mem x X → ∃ u, M.mem u A ∧ Rd_entry_d (z x) u D ∧ Rd_entry_d u (π x) F) : Rj_rel_d X G (fun x y => π x = y) := by
  have read := board (fun x y => ∃ u, M.mem u H ∧ Rd_entry_d x u D ∧ Rd_entry_d u y F) (by
    let l : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
    let r : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
    apply ((cell.rename_l l).conj_l (native.rename_l r)).exists_l.iff_l
    intro x
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩,fun ⟨u,uh,h⟩ => ⟨⟨u,uh⟩,h⟩⟩)
  apply (read.pre_l alg run).congr_l
  intro x xx y _
  obtain_dep ⟨u,ua,xu,ux⟩ := lane x xx
  constructor
  · rintro ⟨v,vh,xv,vy⟩
    have eq := dj_span_single_l (fwd x xx) vh (names.sub u ua) xv xu
    exact (fn0_function_l k names.fn).1.2 u _ y ux (eq ▸ vy)
  · intro eq
    exact ⟨u,names.sub _ ua,xu,eq ▸ ux⟩

end YesMetaZFC.SetTheory.InnerModel
