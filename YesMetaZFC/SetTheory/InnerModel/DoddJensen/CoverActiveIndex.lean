import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveIndexCode

/-! # 最高像之前的每个序数都有目标内编号

按带谓词长超幂交付的全称存在律逐一搬运编号，允许编号域变化。
不要求源编号族同时属于源层的某个成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ v c H R E d T S V δ m X U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c H R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1

theoremₛ Dj_table_push_d.index_transfer_l {τ : M.Domain}
    (push : Dj_table_push_d k src dst m)
    (s : Dj_bounded_map_d H T m)
    (km : Rd_entry_d κ δ m) (vm : Rd_entry_d v τ m)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ v) :
    ∀ ζ, M.mem ζ δ → ∃ g, M.mem g T ∧ M.IsSetInjectionFromTo I g ζ τ := by
  obtain ⟨kh,dt⟩ := s.graph.bound_l km
  obtain ⟨vh,vt⟩ := s.graph.bound_l vm
  let ρ : Env N 2 := ⟨Fin.cases ⟨κ,kh⟩ (fun _ => ⟨v,vh⟩),fun _ => ⟨κ,kh⟩⟩
  let η : Env P 2 := ⟨Fin.cases ⟨δ,dt⟩ (fun _ => ⟨τ,vt⟩),fun _ => ⟨δ,dt⟩⟩
  let p : Formula 1 4 := .imp (.mem (.bound 1) (.bound 2))
    (co_inj0_m (.bound 1) (.bound 3) .newest)
  have dp : p.IsDelta0 := .imp (.mem ..) (co_inj0_delta_l ..)
  have cp : p.FreeClosed := ⟨⟨rfl,rfl⟩,by simp -implicitDefEqProofs⟩
  let φ : Formula 1 3 := .existsE (pr_base_m p)
  have hp : Pr_sigma1_d φ := .existsE (.bounded (.pure dp))
  have cf : φ.FreeClosed := pr_base_closed_l p cp
  have all (x : N.Domain) : Formula.satisfies (ρ.push x) φ := by
    have choose : ∃ f, M.mem f H ∧ (M.mem x.val κ → M.IsSetInjectionFromTo I f x.val v) := by
      by_cases xk : M.mem x.val κ
      · obtain_dep ⟨f,fx,inj⟩ := num x.val xk
        exact ⟨f,fx,fun _ => inj⟩
      exact ⟨κ,kh,fun h => (xk h).elim⟩
    obtain_dep ⟨f,fh,law⟩ := choose
    refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨f,fh⟩,
      (pr_base_sat_l I k src s.source _ p dp).mpr ?_⟩
    simp only [p,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      co_inj0_sat_l Z.1,co_inj0_iff_l k]
    exact law
  intro ζ zd
  obtain ⟨y,fy⟩ := (Formula.satisfies_exists_iff ..).mp
    (push hp cf ρ η (Fin.cases km (fun _ => vm)) all ⟨ζ,s.target δ dt ζ zd⟩)
  have read := (pr_base_sat_l I k dst s.target _ p dp).mp fy
  simp only [p,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    co_inj0_sat_l Z.1,co_inj0_iff_l k] at read
  exact ⟨y.val,y.property,read zd⟩


end YesMetaZFC.SetTheory.InnerModel
