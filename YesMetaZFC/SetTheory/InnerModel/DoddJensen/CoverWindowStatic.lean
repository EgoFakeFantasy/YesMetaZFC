import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFirst
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaDecode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenProgram

/-! # 读内参数，而不把外主码当成基

将原基 A 作第零槽，在任意第二谓词 V 的结构中统一编译 Σ₁ 式。
传递图的证明使用同一条编译结果，故不向图预支任意新参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_static_l {n} {φ : Formula 1 n}
    (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {l N c X B U R : M.Domain} (bx : Spred_d I l X B N) (sx : Spred_d I c X U R),
        M.TransitiveSet X → ∀ bx' : M.mem B X,
        ∀ ρ : Env (smdl_structure_l I (R := N) bx.1.2.1) n,
        ∀ ξ : Env (smdl_structure_l I (R := R) sx.1.2.1) n,
          ρ.bound = ξ.bound → (Formula.satisfies (ξ.push ⟨B,bx'⟩) ψ ↔ Formula.satisfies ρ φ) := by
  induction hp with
  | @bounded n φ d =>
    obtain ⟨ψ,dp,cl,read⟩ := dj_predicate_delta_l k d cp
    refine ⟨pr_base_m ψ,.bounded (.pure dp),pr_base_closed_l _ cl,?_⟩
    intro l N c X B U R bx sx tx bx' ρ ξ eq
    rw [pr_base_sat_l I k sx tx _ _ dp]
    refine (Formula.closed_env_l ψ cl ?_).trans (read bx tx ρ)
    exact funext (Fin.cases rfl (fun i => congrArg Subtype.val (congrFun eq.symm i)))
  | @existsE n φ d ih =>
    obtain ⟨ψ,dp,cl,read⟩ := ih cp
    let r : Fin (n+2) → Fin (n+2) := Fin.cases (Fin.succ 0) (Fin.cases 0 (fun i => i.succ.succ))
    let w := fun i => Term.bound (r i)
    have cw := (Definitional.Formula.freeClosed_bind_iff_of_closed w (fun _ => rfl) ψ).mpr cl
    refine ⟨.existsE (ψ.bind w),.existsE (dp.bind_l w),cw,?_⟩
    intro l N c X B U R bx sx tx bx' ρ ξ eq
    simp only [Formula.satisfies_exists_iff]
    refine exists_congr fun x => ?_
    refine (Formula.satisfies_rename _ r ψ).trans ((Formula.closed_env_l ψ cl ?_).trans
      (read bx sx tx bx' (ρ.push x) (ξ.push x) ?_))
    · exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    exact funext (Fin.cases rfl (fun i => congrFun eq i))

theoremₛ Spred_s1map_d.window_static_l {e W l N}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (ba : Rd_entry_d B A j) (bx : Spred_d I l X B N) (ay : Spred_d I e Y A W) :
    Spred_s1map_d I l N e W j bx.1 ay.1 := by
  refine ⟨f.inject,?_⟩
  intro n φ cp hp ρ ξ rep
  obtain ⟨ψ,dp,cl,read⟩ := dj_window_static_l Z hp cp
  let ρ' : Env (smdl_structure_l I (R := R) sx.1.2.1) n := ⟨ρ.bound,ρ.free⟩
  let ξ' : Env (smdl_structure_l I (R := S) sy.1.2.1) n := ⟨ξ.bound,ξ.free⟩
  have b := f.inject.1.input_mem_of_pairMember ba
  have a := f.inject.1.output_mem_of_pairMember ba
  exact (read bx sx tx b ρ ρ' rfl).symm.trans
    ((f.source ψ cl dp (ρ'.push ⟨B,b⟩) (ξ'.push ⟨A,a⟩) (Fin.cases ba rep)).trans
      (read ay sy ty a ξ ξ' rfl))

end YesMetaZFC.SetTheory.InnerModel
