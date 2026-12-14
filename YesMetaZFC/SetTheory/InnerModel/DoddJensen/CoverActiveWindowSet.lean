import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveWindowMatch

/-! # 严格分支中将整个原像窗口做成层内集合

只要求对窗口内每个元素分别取传递容器及编号，没有预设这些
见证由一张层内编号表收齐。严格分支前一层本身给出分离的底集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Ra_first_gap_d.window_set_l
    (gap : Ra_first_gap_d R η E α H L)
    (et : M.MemberSubset E T) (th : M.mem T H) (vh : M.mem ν H)
    (tr : M.TransitiveSet E)
    (box : ∀ x, M.mem x E → ∃ A f, M.mem A E ∧ M.mem f E ∧
      M.TransitiveSet A ∧ M.mem x A ∧ M.IsSetInjectionFromTo I f A ν)
    (back : ∀ ⦃A f⦄, M.TransitiveSet A → M.mem A H → M.mem f H →
      M.IsSetInjectionFromTo I f A ν → M.mem A E) :
    M.mem E H := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (.conj (Formula.isTransitive .newest) (.conj (.mem (.bound 1) .newest)
        (Formula.existsMem (.bound 2) (co_inj0_m (.bound 1) (.bound 4) .newest))))
    delta0 := deltaₛ .existsMem _ (.conj (Formula.isTransitive_delta0 _) (.conj (.mem ..)
      (.existsMem _ (co_inj0_delta_l ..)))) }
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => ν),fun _ => T⟩
  have law x : φ.denote ρ x ↔ ∃ A, M.mem A T ∧ M.TransitiveSet A ∧ M.mem x A ∧
      ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f A ν := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff,co_inj0_sat_l Z.1,co_inj0_iff_l k]
    rfl
  obtain_dep ⟨D,dh,sep⟩ := ja_separation_l Z gap.ordinal gap.level th φ ρ
    (Fin.cases th (fun _ => vh))
  have sub := ja_value_trans_l K gap.level T th
  have eq : D = E := Z.1.eq_of_same_members D E fun x => (sep x).trans (by
    rw [law]
    constructor
    · rintro ⟨_,A',at',ta,xa,f',ft,inj⟩
      exact tr A' (back ta (sub A' at') (sub _ ft) inj) x xa
    · intro xe
      obtain_dep ⟨A',f',ae,fe,ta,xa,inj⟩ := box x xe
      exact ⟨et x xe,A',et _ ae,ta,xa,f',et _ fe,inj⟩)
  exact eq ▸ dh

end YesMetaZFC.SetTheory.InnerModel
