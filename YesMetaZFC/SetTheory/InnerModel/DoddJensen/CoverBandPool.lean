import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenIdentity

/-! # 混合支撑的内码代表

外表 e : κ → s 属于 E。内表 u : s → H 是 H 上的模型内 Σ₁ 程序；
既不要求 E ⊆ H，也不要求 e 或复合函数在 H 中。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable {G : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_band_rep_d / dj_band_rep_m (ω κ η c H E f) in M using k, k.1 :=
  ⟪∃ s ∈ η, ∃ e ∈ E, ∃ u, Fn0_d(κ,s,e) ∧ Fn0_d(s,H,u) ∧
    Dj_sigma_rep_d(ω,s,c,H,u) ∧ Cp0_d(κ,s,H,e,u,f)⟫

variable (k : M.Models KP) in
set_predicate Dj_band_pool_d / dj_band_pool_m (ω κ η c H E G) in M using k, k.1 :=
  ⟪∀ f, f ∈ G ↔ Fn0_d(κ,H,f) ∧ Dj_band_rep_d(ω,κ,η,c,H,E,f)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dj_band_pool_l : ∃ G, Dj_band_pool_d k ω κ η c H E G := by
  obtainₛ S, space := ⟪κ ⟶ H⟫ using I
  obtainₛ G, sep := ⟪f ∈ S | Dj_band_rep_d(ω,κ,η,c,H,E,f)⟫ via Z
  exact ⟨G,fun f => (sep f).trans (and_congr
    ((space f).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)⟩

theoremₛ Dj_band_pool_d.band_column_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (se : M.mem s η) (fe : M.mem f E) (ff : Fn0_d κ s f)
    (sp : Dj_sigma_pool_d k ω s c H U) (gu : M.mem g U) :
    ∃ v, M.mem v G ∧ Cp0_d κ s H f g v := by
  obtain ⟨fg,rep⟩ := (sp g).mp gu
  obtain_dep ⟨v,cp⟩ := cp0_exists_l k ff fg
  exact ⟨v,(pool v).mpr ⟨cp.1,s,se,f,fe,g,ff,fg,rep,cp⟩,cp⟩

end YesMetaZFC.SetTheory.InnerModel
