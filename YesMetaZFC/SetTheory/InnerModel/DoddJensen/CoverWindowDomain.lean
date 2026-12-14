import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeFix
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowClosure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStrictComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRestriction

/-! # 低窗口的相对闭性

既允许窗口本身是 Jensen 层，也允许它是上层收回所有小子集的
传递低部。后一种情况不把 H(η) 对象误认为由同一基关系生成。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ : M.Domain} {Φ : List Lr_formula}

structure Dj_window_domain_d (A η E : M.Domain) : Prop where
  low : M.MemberSubset η E
  closed : Ra_closed_d A E
  enclose : ∀ ⦃x⦄, M.mem x E → ∃ T, M.mem T E ∧ M.TransitiveSet T ∧ M.mem x T
  sep : ∀ ⦃t⦄, M.mem t E → ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n),
    (∀ i, M.mem (ρ.bound i) E) → ∃ U, M.mem U E ∧ ∀ x, M.mem x U ↔ M.mem x t ∧ φ.denote ρ x
  select : ∀ ⦃s t⦄, M.mem s E → M.mem t E → ∀ {n} (φ : Delta0BinarySchema n) (ρ : Env M n),
    (∀ i, M.mem (ρ.bound i) E) → (∀ i, M.mem i s → ∃ y, M.mem y t ∧ φ.denote ρ y i) →
    ∃ f, M.mem f E ∧ Fn0_d s t f ∧ ∀ i y, Rd_entry_d i y f → φ.denote ρ y i

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ja_value_d.window_domain_l (oe : M.IsOrdinal η) (le : Ja_value_d A η E) :
    Dj_window_domain_d A η E :=
  ⟨ja_value_ordinals_l K oe le,ja_value_closed_l K oe le,
    fun _ xe => ja_transitive_enclosure_l Z le xe,
    fun _ te => ja_separation_l Z oe le te,fun _ _ se te => ja_uniform_l Z oe le se te⟩

theoremₛ dj_window_domain_l (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (lo : M.MemberSubset η E) (sub : M.MemberSubset E Y) (cl : Rd_closed_d E)
    (env : ∀ ⦃x⦄, M.mem x E → ∃ T, M.mem T E ∧ M.TransitiveSet T ∧ M.mem x T)
    (cut : ∀ ⦃s t⦄, M.mem s E → M.mem t Y → M.MemberSubset t s → M.mem t E) :
    Dj_window_domain_d A η E := by
  refine ⟨lo,⟨cl,?_⟩,env,?_,?_⟩
  · intro s se t witness
    exact cut se ((ja_value_closed_l K oa ly).2 s (sub s se) t witness)
      (fun x xt => (witness.1 x xt).1)
  · intro t te n φ ρ inside
    obtain_dep ⟨u,uy,read⟩ := ja_separation_l Z oa ly (sub t te) φ ρ (fun i => sub _ (inside i))
    exact ⟨u,cut te uy (fun x xu => ((read x).mp xu).1),read⟩
  · intro s t se te n φ ρ inside total
    obtain_dep ⟨f,fy,fn,sel⟩ := ja_uniform_l Z oa ly (sub s se) (sub t te) φ ρ
      (fun i => sub _ (inside i)) total
    obtain_dep ⟨V,ve,sq⟩ := ja_prod_l k cl se te
    exact ⟨f,cut ve fy (fun x xf => (sq x).mpr (fn.1 x xf)),fn,sel⟩

end YesMetaZFC.SetTheory.InnerModel
