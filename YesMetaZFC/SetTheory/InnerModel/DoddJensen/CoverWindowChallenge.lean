import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension

/-! # 同一壳上迟选参数的反击表

D 是可能的参数域，F 是每个请求截取的目标。门 G 是任意模型内
二元关系：G(p,Y) 表示此参数在请求 Y 下有一份所需见证。
若某个小请求使见证失败，就为 p 预先选一份这种请求；否则可取空集。
整个表只用一次模型内的选择，不对壳外的类任取选择函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


variable (kp : M.Models KP) in
private set_predicate Dj_window_challenge_d / dj_window_challenge_m (μ T G p Y) in M
    using kp, kp.1, (kp_pair_l kp) :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) ∧
    (rd_entry0_sat_l(p,Y,G) → ∀ W ∈ T,
      Formula.satisfies_cardinalLessOrEqual_iff(W,μ) → rd_entry0_sat_l(p,W,G))⟫

theoremₛ dj_window_challenge_l (D F G μ : M.Domain) :
    ∃ T f, M.IsPowerSetOf T F ∧ M.IsSetFunctionFromTo I f D T ∧
      ∀ p Y, Rd_entry_d p Y f → M.CardinalLessOrEqual I Y μ ∧
        (Rd_entry_d p Y G → ∀ W, M.MemberSubset W F →
          M.CardinalLessOrEqual I W μ → Rd_entry_d p W G) := by
  obtainₛ T,pow := ⟪𝒫(F)⟫
  let φ : BinarySchema 3 := ⟨closedₛ dj_window_challenge_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [μ,T,G].get i,fun _ => μ⟩
  have read p Y : φ.denote ρ p Y ↔ Dj_window_challenge_d k μ T G p Y :=
    readₛ dj_window_challenge_sat_l k ..
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := D) (Y := T) (by
    intro p _
    by_cases all : ∀ W, M.mem W T → M.CardinalLessOrEqual I W μ → Rd_entry_d p W G
    · obtainₛ o,z := ⟪∅[M]⟫
      exact ⟨o,(pow o).mpr (fun a ha => (z a ha).elim),
        (read _ _).mpr ⟨ZF.exists_inclusionInjection Z I (fun a ha => (z a ha).elim),fun _ => all⟩⟩
    · apply Classical.byContradiction
      intro none
      exact all fun W wt sm => Classical.byContradiction fun neg =>
        none ⟨W,wt,(read _ _).mpr ⟨sm,fun yes => (neg yes).elim⟩⟩)
  refine ⟨T,f,pow,fn,?_⟩
  intro p Y py
  obtain ⟨sm,rule⟩ := (read p Y).mp (pick p Y py)
  exact ⟨sm,fun hit W sub => rule hit W ((pow W).mpr sub)⟩

end YesMetaZFC.SetTheory.InnerModel
