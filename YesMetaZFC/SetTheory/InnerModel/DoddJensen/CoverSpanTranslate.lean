import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanFill

/-! # 只沿两枚已证有效的中间名读上层成员关系 -/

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


theoremₛ dj_span_translate_l {G : M.Domain → Prop} (alg : Rj_algebra_d κ X G)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (top : Spred_d I d L Q W)
    (names : Dj_names_d k ω src top A F) (tl : M.TransitiveSet L)
    (z π : M.Domain → M.Domain)
    (run : Rj_expr_d X G z)
    (fwd : ∀ x, M.mem x X → Dj_span_name_d H D (z x))
    (lane : ∀ x, M.mem x X → ∃ u, M.mem u A ∧ Rd_entry_d (z x) u D ∧ Rd_entry_d u (π x) F) : Rj_rel_d X G (fun x y => M.mem (π x) (π y)) := by
  obtain ⟨T,test,move⟩ := names.read (dj_span_query_mem_l Z top tl) true
  let pair (u v : N.Domain) : Fin 2 → N.Domain := Fin.cases u (fun _ => v)
  let ask := fun x y => ∃ hx : M.mem x H, ∃ hy : M.mem y H, T (pair ⟨x,hx⟩ ⟨y,hy⟩)
  have query : Dj_query_d N (n := 2) (fun x => ask (x 0).val (x 1).val) := by
    apply test.iff_l
    intro x
    have eq : pair (x 0) (x 1) = x := funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))
    constructor
    · intro h
      exact ⟨(x 0).property,(x 1).property,eq.symm ▸ h⟩
    · rintro ⟨_,_,ha⟩
      exact eq ▸ ha
  have both := board (fun x y => ∃ u, M.mem u H ∧ ∃ v, M.mem v H ∧
    Rd_entry_d x u D ∧ Rd_entry_d y v D ∧ ask u v)
    (Dj_query_d.span_two_l Z src cell (T := ask) query)
  apply ((both.pre_l alg run).post_l alg run).congr_l
  intro x xx y yy
  obtain_dep ⟨u,ua,xu,ux⟩ := lane x xx
  obtain_dep ⟨v,va,yv,vy⟩ := lane y yy
  have uh := names.sub u ua
  have vh := names.sub v va
  have key : T (pair ⟨u,uh⟩ ⟨v,vh⟩) ↔ M.mem (π x) (π y) := by
    let w : Fin 2 → {r // M.mem r L} :=
      Fin.cases ⟨π x,(names.fn.bound_l ux).2⟩ (fun _ => ⟨π y,(names.fn.bound_l vy).2⟩)
    exact move _ w (Fin.cases ⟨ua,ux⟩ (Fin.cases ⟨va,vy⟩ fun j => j.elim0))
  constructor
  · rintro ⟨i,ih,l,lh,xi,yl,_,_,yes⟩
    obtain rfl := dj_span_single_l (fwd x xx) ih uh xi xu
    obtain rfl := dj_span_single_l (fwd y yy) lh vh yl yv
    exact key.mp yes
  · intro yes
    exact ⟨u,uh,v,vh,xu,yv,uh,vh,key.mpr yes⟩

end YesMetaZFC.SetTheory.InnerModel
