import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowDouble

/-! # 壳前为任意迟选参数挑见证

见证总性在整个参数域上给出。先在模型内部用收集再选择函数；
入壳后才能对在值域中的参数取出同在值域中的见证。若见证
本身很小，原壳的小集封闭性还给出了它的逐点命中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


theoremₛ dj_window_supply_l {n} (inf : M.IsInfiniteCardinal I ω μ)
    (D : M.Domain) (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ p, M.mem p D → ∃ Y, φ.denote ρ p Y)
    (extra : M.CardinalLessOrEqual I E μ) :
    ∃ E₁, M.CardinalLessOrEqual I E₁ μ ∧ M.MemberSubset E E₁ ∧
      ∀ {δ κ B j : M.Domain} {Φ : List Lr_formula}, Dj_hull_map_d k ω μ δ κ B j Φ →
        (∀ y, M.mem y E₁ → ∃ x, Rd_entry_d x y j) →
        ∀ p, M.mem p D → (∃ a, Rd_entry_d a p j) →
          ∃ Y, φ.denote ρ p Y ∧
            (M.CardinalLessOrEqual I Y μ → ∀ y, M.mem y Y → ∃ x, Rd_entry_d x y j) := by
  obtain_dep ⟨T,bound⟩ := ZF.collection_exists_d Z φ ρ D total
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ bound
  obtainₛ E₀,put := ⟪E ∪ {f}⟫
  obtainₛ E₁,ins := ⟪E₀ ∪ {T}⟫
  refine ⟨E₁,ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra put) ins,
    fun x h => (ins x).mpr (.inl ((put x).mpr (.inl h))),?_⟩
  intro δ κ B j Φ h hit p pd seen
  obtain_dep ⟨Y,py,_,all⟩ := h.window_response_l C hw fn pd
    (hit f ((ins _).mpr (.inl ((put _).mpr (.inr rfl))))) (hit T ((ins _).mpr (.inr rfl))) seen
  exact ⟨Y,pick p Y py,all⟩

end YesMetaZFC.SetTheory.InnerModel
