import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalTotal

/-! # 唯一读名截面与内在恒等补支的成员关系 -/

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


theoremₛ dj_span_cells_l {G : M.Domain → Prop} {π : M.Domain → M.Domain}
    (alg : Rj_algebra_d κ X G) (tr : M.TransitiveSet H)
    (board : ∀ T : M.Domain → M.Domain → Prop, Dj_query_d N (n := 2)
      (fun x => T (x 0).val (x 1).val) → Rj_rel_d X G T)
    (cell : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D))
    (ran : ∀ t, M.mem t X → M.mem (π t) H)
    (good : ∀ t, M.mem t X → Dj_span_name_d H D t →
        ∀ u, M.mem u H → (Rd_entry_d t u D ↔ π t = u))
    (bad : ∀ t, M.mem t X → ¬ Dj_span_name_d H D t → π t = t) :
    Rj_rel_d X G (fun x y => M.mem (π x) (π y)) := by
  have mem := dj_span_query_mem_l Z src tr
  have left := board (fun x y => ∃ u, M.mem u H ∧ Rd_entry_d x u D ∧ M.mem u y) (by
    let l : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
    let r : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
    apply ((cell.rename_l l).conj_l (mem.rename_l r)).exists_l.iff_l
    intro x
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩,fun ⟨u,uh,h⟩ => ⟨⟨u,uh⟩,h⟩⟩)
  have right := board (fun x y => ∃ v, M.mem v H ∧ Rd_entry_d y v D ∧ M.mem x v) (by
    let l : Fin 2 → Fin 3 := Fin.cases 2 (fun _ => 0)
    let r : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
    apply ((cell.rename_l l).conj_l (mem.rename_l r)).exists_l.iff_l
    intro x
    exact ⟨fun ⟨v,h⟩ => ⟨v.val,v.property,h⟩,fun ⟨v,vh,h⟩ => ⟨⟨v,vh⟩,h⟩⟩)
  have both := board (fun x y => ∃ u, M.mem u H ∧ ∃ v, M.mem v H ∧
      Rd_entry_d x u D ∧ Rd_entry_d y v D ∧ M.mem u v)
    (Dj_query_d.span_two_l Z src cell (T := M.mem) mem)
  have a := dj_span_name_l Z src alg tr board cell
  have b := a.flip_l alg
  have c := (a.and_l alg b).and_l alg both
  have l := (a.and_l alg (b.neg_l alg)).and_l alg left
  have r := ((a.neg_l alg).and_l alg b).and_l alg right
  have n := ((a.neg_l alg).and_l alg (b.neg_l alg)).and_l alg alg.membership_l
  apply (c.or_l alg (l.or_l alg (r.or_l alg n))).congr_l
  intro x xx y yx
  constructor
  · rintro (⟨⟨a,b⟩,u,uh,v,vh,xu,yv,e⟩|⟨⟨a,b⟩,u,uh,xu,e⟩|⟨⟨a,b⟩,v,vh,yv,e⟩|⟨⟨a,b⟩,e⟩)
    · rw [(good x xx a u uh).mp xu,(good y yx b v vh).mp yv]
      exact e
    · rw [(good x xx a u uh).mp xu,bad y yx b]
      exact e
    · rw [bad x xx a,(good y yx b v vh).mp yv]
      exact e
    · rw [bad x xx a,bad y yx b]
      exact e
  · intro e
    by_cases a : Dj_span_name_d H D x
    · have xu := (good x xx a _ (ran x xx)).mpr rfl
      by_cases b : Dj_span_name_d H D y
      · exact .inl ⟨⟨a,b⟩,_,ran x xx,_,ran y yx,xu,(good y yx b _ (ran y yx)).mpr rfl,e⟩
      · exact .inr (.inl ⟨⟨a,b⟩,_,ran x xx,xu,(bad y yx b) ▸ e⟩)
    · by_cases b : Dj_span_name_d H D y
      · exact .inr (.inr (.inl ⟨⟨a,b⟩,_,ran y yx,(good y yx b _ (ran y yx)).mpr rfl,(bad x xx a) ▸ e⟩))
      · exact .inr (.inr (.inr ⟨⟨a,b⟩,(bad x xx a) ▸ (bad y yx b) ▸ e⟩))

end YesMetaZFC.SetTheory.InnerModel
