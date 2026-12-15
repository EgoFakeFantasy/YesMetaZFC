import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandFull

/-! # 后继 Jensen 层固定序数的内部尾归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

/-- 仅从有界初等及源的 rud 闭性，固定序数段上端的整个内部 ω 尾。
不假定该尾在外部可由自然数穷举。 -/
theoremₛ Spred_s0map_d.band_tail_l {v}
    (hw : M.IsOmega ω) (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (add : M.IsOrdinalAddition I v s ω) (ss : Rd_entry_d s s j)
    (low : ∀ i, M.mem i s → Rd_entry_d i i j) :
    ∀ i, M.mem i v → Rd_entry_d i i j := by
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
    (Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1))
    (rd_entry0_m .newest .newest (.bound 3))) }
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => j), fun _ => s⟩
  have sat i : φ.denote ρ i ↔ ∀ y, M.IsOrdinalAddition I y s i → Rd_entry_d y y j := by
    simp only [φ, schema_read, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isOrdinalAddition_iff I Z.1, rd_entry0_sat_l Z.1]
    rfl
  have all : ∀ i, M.mem i ω → φ.denote ρ i := by
    apply hw.induction _ (ZF.separation_exists_d Z φ ρ ω)
    · intro e he
      exact (sat e).mpr (fun y hy => ((ZF.ordinalAddition_zero_iff Z I he).mp hy).symm ▸ ss)
    · intro i iw ih l il
      apply (sat l).mpr
      intro y hy
      obtain_dep ⟨x,hx,xy⟩ := (ZF.ordinalAddition_successor_iff Z I (hw.members_areOrdinals k i iw) il).mp hy
      have xx := (sat i).mp ih x hx
      have yx := rd_succ_closed_l k cl (f.inject.1.input_mem_of_pairMember xx) xy
      obtain_dep ⟨z,_,yz⟩ := f.inject.1.2.2 y yx
      let ψ := KP.succ0_m (.bound 0 : Term 2) (.bound 1)
      let ξ (t : M.Domain) : Env M 2 := ⟨Fin.cases t (fun _ => x),fun _ => x⟩
      have read t : Formula.satisfies (ξ t) ψ ↔ M.SuccessorOf t x :=
        KP.succ0_sat_l Z.1 (ξ t) (.bound 0) (.bound 1)
      have dp : ψ.IsDelta0 := KP.succ0_delta_l ..
      have cp : ψ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
      have same := Spred_s0map_d.base_l I k sx sy f tx ty dp cp (ξ y) (ξ z) (Fin.cases yz (fun _ => xx))
      have eq := Structure.SuccessorOf.eq Z.1 ((read z).mp (same.mp ((read y).mpr xy))) xy
      exact eq ▸ yz
  intro i iv
  rcases (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal k) add).mp iv with lower | ⟨n,nw,xn⟩
  · exact low i lower
  · exact (sat n).mp (all n nw) i xn

end YesMetaZFC.SetTheory.InnerModel
