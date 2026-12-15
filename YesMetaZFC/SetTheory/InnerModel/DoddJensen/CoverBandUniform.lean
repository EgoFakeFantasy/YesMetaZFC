import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandStatic

/-! # 异谓词的统一化只申请实际有解的原查询 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {P G : M.Domain}

theoremₛ Dj_band_select_d.band_uniform_l (lh : Ja_value_d A α H) (ah : M.mem A H)
    (src : Spred_d I c H P R) (base : Spred_d I d H A S)
    (constants : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g)
    (part : Dj_band_select_d k src κ G) : Dj_table_uniform_d k base κ G := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  intro n h hg φ hp cp all
  obtain ⟨b,ψ,τ,dψ,cψ,read⟩ := (dj_amen_translate_l Z lh base src ah hp cp).band_pin_l
  obtain_dep ⟨r,rr⟩ := Classical.axiomOfChoice (fun j : Fin b => constants (τ j).val (τ j).property)
  let l : Fin (n+b) → M.Domain := Fin.addCases h r
  have lg : ∀ i, M.mem (l i) G := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [l, Fin.addCases_left] using hg i
    | right i => simpa only [l, Fin.addCases_right] using (rr i).1
  obtain_dep ⟨f,fg,pick⟩ := part dψ cψ l lg
  refine ⟨f,fg,fun i ik => ?_⟩
  obtain ⟨ρ,hit,y,yes⟩ := all i ik
  let u : Fin n → N.Domain := ρ.bound
  let v : Fin b → N.Domain := τ
  let ξ : Env N (n+b) := ⟨Fin.addCases u v,fun _ => Classical.choice N.nonempty⟩
  have val : ∀ j, Rd_entry_d i (ξ.bound j).val (l j) := by
    intro j
    cases j using Fin.addCases with
    | left j =>
      have eq : (ξ.bound (Fin.castAdd b j)).val = (ρ.bound j).val := by
        change (Fin.addCases u v (Fin.castAdd b j) : N.Domain).val = (u j).val
        rw [Fin.addCases_left]
      rw [eq]
      simpa only [l, Fin.addCases_left] using hit j
    | right j =>
      have eq : (ξ.bound (Fin.natAdd n j)).val = (τ j).val := by
        change (Fin.addCases u v (Fin.natAdd n j) : N.Domain).val = (v j).val
        rw [Fin.addCases_right]
      rw [eq]
      simpa only [l, Fin.addCases_right] using (rr j).2 i ik
  have test (y : N.Domain) :
      Formula.satisfies (ξ.push y) ψ ↔ Formula.satisfies (ρ.push y) φ := by
    refine (read ρ.bound y).trans (Formula.closed_env_l φ cp ?_)
    exact funext (Fin.cases rfl (fun _ => rfl))
  have ex : Formula.satisfies ξ (.existsE ψ) :=
    (Formula.satisfies_exists_iff ..).mpr ⟨y,(test y).mpr yes⟩
  obtain ⟨x,ix,ok⟩ := pick i ik ξ val ex
  exact ⟨ρ.push x,Fin.cases ix hit,(test x).mp ok⟩

end YesMetaZFC.SetTheory.InnerModel
