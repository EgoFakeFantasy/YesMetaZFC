import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 外部坐标表在小层所给取值域中的选择

见证良序来自内层 L；参数只在框架的源 X 中，不假设 X 包含于高层，
也不要求取值域 E 等于框架原坐标 κ。采用 ja_bounded_choice_l 的最小元图。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Dj_frame_d.band_select_l (fr : Dj_frame_d k κ X δ Y j)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α L) (le : M.MemberSubset L X)
    (hD : M.mem D X) (inL : M.mem E L)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (hρ : ∀ i, M.mem (ρ.bound i) X)
    (total : ∀ i, M.mem i D → ∃ v, M.mem v E ∧ φ.toBinarySchema.denote ρ v i) :
    ∃ f, M.mem f X ∧ Fn0_d D E f ∧ ∀ i v, Rd_entry_d i v f → φ.toBinarySchema.denote ρ v i := by
  obtain_dep ⟨R,rl,wo⟩ := ja_bounded_order_l Z oa lx inL
  have hE := le E inL
  have hR := le R rl
  have c := fr.closed
  obtain_dep ⟨P, hP, hp⟩ := c.exists_l k .prod hD hE hD
  let η := ((ρ.push R).push E).push D
  let ψ : Delta0UnarySchema (n+3) := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (binary_pred_m (rw_fiber_min_s φ).toBinarySchema (fun i => .bound i.succ.succ.succ.succ) .newest (.bound 1))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ((rw_fiber_min_s φ).delta0.bind_l _))) }
  have sat p : ψ.toUnarySchema.denote η p ↔ ∃ i, M.mem i D ∧ ∃ v, M.mem v E ∧
      KPair_d M p i v ∧ Rw_fiber_min_d (φ.toBinarySchema.denote ρ) E R v i := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l k.1, binary_pred_sat_l]
    change (∃ i, M.mem i D ∧ ∃ v, M.mem v E ∧ KPair_d M p i v ∧
      (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push R).push E) v i) ↔ _
    simp only [rw_fiber_min_sat_l k]
  obtain_dep ⟨f, hf, hF⟩ := fr.sep hP ψ η (Fin.cases hD (Fin.cases hE (Fin.cases hR hρ)))
  have row p (hp : M.mem p f) := (sat p).mp ((hF p).mp hp).2
  have read i v : Rd_entry_d i v f ↔ M.mem i D ∧ Rw_fiber_min_d (φ.toBinarySchema.denote ρ) E R v i := by
    constructor
    · rintro ⟨p, hpair, hpf⟩
      obtain_dep ⟨j, hj, w, _, hq, hw⟩ := row p hpf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hpair
      exact ⟨hj, hw⟩
    · rintro ⟨hi, hv⟩
      obtain ⟨p, hpair⟩ := (kp_pair_l k).total i v
      exact ⟨p, hpair, (hF p).mpr ⟨(hp p).mpr ⟨i, v, hi, hv.1, hpair⟩,
        (sat p).mpr ⟨i, hi, v, hv.1, hpair, hv⟩⟩⟩
  refine ⟨f, hf, ⟨?_, ?_, ?_⟩, fun i v h => ((read i v).mp h).2.2.1⟩
  · intro p hp
    obtain_dep ⟨i, hi, v, hv, hpair, _⟩ := row p hp
    exact ⟨i, hi, v, hv, hpair⟩
  · intro i hi
    obtain_dep ⟨v, hv⟩ := rw_fiber_min_exists_l k φ ρ wo (total i hi)
    exact ⟨v, hv.1, (read i v).mpr ⟨hi, hv⟩⟩
  · exact fun i _ v _ w _ hv hw => rw_fiber_min_unique_l k wo ((read i v).mp hv).2 ((read i w).mp hw).2
end YesMetaZFC.SetTheory.InnerModel
