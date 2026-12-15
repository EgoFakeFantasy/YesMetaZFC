import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandCross

/-! # 从同一库存的逐行选值取得区分性 -/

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
variable {src : Spred_d I c H P R}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

theoremₛ Dj_table_uniform_d.band_separate_l (fn : ∀ g, M.mem g G → Fn0_d κ H g)
    (tr : M.TransitiveSet H) (pick : Dj_table_uniform_d k src κ G) :
    Dj_distinguish_d G := by
  intro a b ag bg
  let φ : Formula 1 3 := .imp (.iff (.mem (.bound 0) (.bound 1)) (.mem (.bound 0) (.bound 2)))
    (Formula.extensionalEq (.bound 1) (.bound 2))
  have d₀ : φ.IsDelta0 := .imp (.iff (.mem ..) (.mem ..)) (.atom ..)
  have c₀ : φ.FreeClosed :=
    ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  let h : Fin 2 → M.Domain := Fin.cases a (fun _ => b)
  have hg : ∀ i, M.mem (h i) G := Fin.cases ag (fun _ => bg)
  have law (ρ : Env N 3) : Formula.satisfies ρ (pr_base_m φ) ↔
      ((M.mem (ρ.bound 0).val (ρ.bound 1).val ↔ M.mem (ρ.bound 0).val (ρ.bound 2).val) →
        (ρ.bound 1).val = (ρ.bound 2).val) := by
    rw [pr_base_sat_l I k src tr _ _ d₀]
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨u,ug,sel⟩ := pick h hg (.bounded (.pure d₀)) (pr_base_closed_l _ c₀) (by
    intro i ik
    obtain_dep ⟨x,xh,ix⟩ := (fn a ag).2.1 i ik
    obtain_dep ⟨y,yh,iy⟩ := (fn b bg).2.1 i ik
    let ξ : Env N 2 := ⟨Fin.cases ⟨x,xh⟩ (fun _ => ⟨y,yh⟩),fun _ => ⟨x,xh⟩⟩
    refine ⟨ξ,Fin.cases ix (fun _ => iy),?_⟩
    by_cases eq : x = y
    · exact ⟨⟨x,xh⟩,(law _).mpr fun _ => eq⟩
    apply Classical.byContradiction
    intro no
    apply eq
    refine Z.1.eq_of_same_members x y fun z => ⟨fun zx => ?_,fun zy => ?_⟩
    · exact Classical.byContradiction fun bad =>
        no ⟨⟨z,tr _ xh _ zx⟩,(law _).mpr fun e => False.elim (bad (e.mp zx))⟩
    · exact Classical.byContradiction fun bad =>
        no ⟨⟨z,tr _ yh _ zy⟩,(law _).mpr fun e => False.elim (bad (e.mpr zy))⟩)
  refine ⟨u,ug,fun i x y z ix iy iz => ?_⟩
  obtain ⟨ρ,ev,sat⟩ := sel i ((fn u ug).bound_l iz).1
  have ex := (fn0_function_l k (fn a ag)).1.2 i _ _ (ev 1) ix
  have ey := (fn0_function_l k (fn b bg)).1.2 i _ _ (ev 2) iy
  have ez := (fn0_function_l k (fn u ug)).1.2 i _ _ (ev 0) iz
  exact ex ▸ ey ▸ ez ▸ (law ρ).mp sat

end YesMetaZFC.SetTheory.InnerModel
