import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeCompare
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull

/-! # 内部低号表迫使初等图逐点固定

把编号的值域作为真实对象传递；没有把像集逐点相等外推到任意函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {c X U R d Y V S j ζ ξ ξ' f F : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
  (g : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include g tx ty

theoremₛ Spred_s0map_d.probe_inj_l (xx : Rd_entry_d ξ ξ' j) (zz : Rd_entry_d ζ ζ j)
    (ff : Rd_entry_d f F j) (inj : M.IsSetInjectionFromTo I f ξ ζ) :
    M.IsSetInjectionFromTo I F ξ' ζ := by
  let φ := co_inj0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (s t r : M.Domain) : Env M 3 := ⟨Fin.cases s (Fin.cases t (fun _ => r)), fun _ => s⟩
  have read s t r : Formula.satisfies (ρ s t r) φ ↔ M.IsSetInjectionFromTo I r s t :=
    (co_inj0_sat_l Z.1 (ρ s t r) .newest (.bound 1) (.bound 2)).trans (co_inj0_iff_l k)
  have law := g.base_l I k sx sy tx ty (p := φ) (co_inj0_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (ρ ξ ζ f) (ρ ξ' ζ F) (Fin.cases xx (Fin.cases zz (fun _ => ff)))
  exact (read ξ' ζ F).mp (law.mp ((read ξ ζ f).mpr inj))

theoremₛ Spred_s0map_d.probe_fixed_l (cl : Rd_closed_d X)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (ox : M.IsOrdinal ξ) (xb : M.mem ξ X) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f ξ ζ) : Rd_entry_d ξ ξ j := by
  obtain_dep ⟨ξ',_,xx⟩ := g.inject.1.2.2 _ xb
  obtain_dep ⟨F,_,ff⟩ := g.inject.1.2.2 _ fx
  have mirror := g.probe_inj_l Z sx sy tx ty xx zz ff inj
  obtain_dep ⟨B,bx,ran⟩ := cl.exists_l k .range fx fx fx
  obtain_dep ⟨C,_,bc⟩ := g.inject.1.2.2 _ bx
  have range := (g.rud_l I k sx sy tx ty .range ff ff ff bc).mp ran
  have sub : M.MemberSubset B ζ := by
    intro y yb
    obtain_dep ⟨_,xy⟩ := (ran y).mp yb
    exact inj.1.output_mem_of_pairMember xy
  have eq := g.low_subset_l Z sx sy tx ty fix zz bc (.inl sub)
  have cover x (hx : M.mem x ξ') : ∃ y, Rd_entry_d y x j := by
    obtain_dep ⟨u,uz,xu⟩ := mirror.1.2.2 x hx
    have ub : M.mem u B := eq.symm ▸ (range u).mpr ⟨x,xu⟩
    obtain_dep ⟨y,yu⟩ := (ran u).mp ub
    obtain_dep ⟨y',_,yy⟩ := g.inject.1.2.2 _ (tx ξ xb y (inj.1.input_mem_of_pairMember yu))
    have yu' := (g.entry_l k sx sy tx ty yy (fix u uz) ff).mp yu
    exact ⟨y,mirror.2 y' x u yu' xu ▸ yy⟩
  have oy := (g.ordinal_l k sx sy tx ty xx).mp ox
  have fixed := (mem_embedding_fixed_l Z tx g.inject (fun _ _ _ _ xy uv =>
    g.mem_l k sx sy xy uv) oy.transitive cover).2
  rcases g.ordinal_progress_l Z sx sy tx ty ox xx with e | h
  · exact e.symm ▸ xx
  · exact fixed _ h

end YesMetaZFC.SetTheory.InnerModel
