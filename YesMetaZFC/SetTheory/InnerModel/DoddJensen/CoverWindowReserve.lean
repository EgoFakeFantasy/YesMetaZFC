import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowResponse

/-! # 反例预算不依赖选壳后才确定的参数

在壳前仅新增两件预约品。任取壳后才指定且在值域内的 p，把本壳
产生的见证用于一份要求逐点命中的小请求，就可得到对所有小请求的
见证存在性。这里不把各个请求的见证偷换为同一见证。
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


theoremₛ dj_window_reserve_l {n} (inf : M.IsInfiniteCardinal I ω μ)
    (D F : M.Domain) (φ : BinarySchema n) (ρ : Env M n)
    (extra : M.CardinalLessOrEqual I E μ) :
    ∃ E₁, M.CardinalLessOrEqual I E₁ μ ∧ M.MemberSubset E E₁ ∧
      ∀ {δ κ B j : M.Domain} {Φ : List Lr_formula}, Dj_hull_map_d k ω μ δ κ B j Φ →
        (∀ y, M.mem y E₁ → ∃ x, Rd_entry_d x y j) →
        ∀ p, M.mem p D → (∃ a, Rd_entry_d a p j) →
          ∃ Y, M.MemberSubset Y F ∧ M.CardinalLessOrEqual I Y μ ∧
            (∀ y, M.mem y Y → ∃ x, Rd_entry_d x y j) ∧
            (φ.denote ρ p Y → ∀ W, M.MemberSubset W F →
              M.CardinalLessOrEqual I W μ → φ.denote ρ p W) := by
  obtainₛ P,pow := ⟪𝒫(F)⟫
  obtainₛ L,add := ⟪D ∪ P⟫
  obtain_dep ⟨G,_,gate⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ L
  obtain_dep ⟨T,f,top,fn,pick⟩ := dj_window_challenge_l C D F G μ
  obtainₛ E₀,put := ⟪E ∪ {f}⟫
  obtainₛ E₁,ins := ⟪E₀ ∪ {T}⟫
  refine ⟨E₁,ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra put) ins,
    fun x h => (ins x).mpr (.inl ((put x).mpr (.inl h))),?_⟩
  intro δ κ B j Φ h hit p pd seen
  obtain_dep ⟨Y,py,yt,all⟩ := h.window_response_l C hw fn pd
    (hit f ((ins _).mpr (.inl ((put _).mpr (.inr rfl))))) (hit T ((ins _).mpr (.inr rfl))) seen
  obtain ⟨small,rule⟩ := pick p Y py
  have sub := (top Y).mp yt
  refine ⟨Y,sub,small,all small,?_⟩
  intro ok W wf sm
  have entry := (gate p Y).mpr ⟨(add p).mpr (.inl pd),
    (add Y).mpr (.inr ((pow Y).mpr sub)),ok⟩
  exact ((gate p W).mp (rule entry W wf sm)).2.2

end YesMetaZFC.SetTheory.InnerModel
