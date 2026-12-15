import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanChart

/-! # 全切片律自身蕴涵上、下行 Σ₁ 保真 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include Z


theoremₛ Dj_bounded_map_d.span_element_l (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d H)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ) :
    Spred_s1map_d I c V d W j src.1 dst.1 := by
  refine ⟨⟨fn0_function_l k m.graph,?_⟩,?_⟩
  · intro x y z xz yz
    let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    let τ : Env M 2 := ⟨fun _ => z,fun _ => z⟩
    let φ : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    have cp : φ.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    have test := m.delta (φ := φ) (.atom ..) cp ρ τ
      (Fin.cases xz (Fin.cases yz fun i => i.elim0))
    exact (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mp
      (test.mpr ((Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mpr rfl))
  · intro n φ cp hp ρ ν move
    let arg := fun i : Fin n => Term.bound (Fin.succ i)
    have ca := (Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cp
    obtain_dep ⟨x,xh⟩ := src.1.2.1
    obtain_dep ⟨y,yl,xy⟩ := m.graph.2.1 x xh
    obtain_dep ⟨t,th,tag⟩ := cl.exists_l k .pair xh xh xh
    obtain_dep ⟨s,_,ts⟩ := m.graph.2.1 t th
    have xt : M.mem x t := (tag x).mpr (.inl rfl)
    have range : ∃ U, M.mem U H ∧ ∀ z, M.mem z U ↔ M.mem z t ∧ Formula.satisfies ρ φ := by
      by_cases h : Formula.satisfies ρ φ
      · exact ⟨t,th,fun _ => (and_iff_left h).symm⟩
      obtain_dep ⟨b,bh,empty⟩ := cl.exists_l k .diff th th th
      exact ⟨b,bh,fun z => iff_of_false
        (fun zb => ((empty z).mp zb).2 ((empty z).mp zb).1) (fun hb => h hb.2)⟩
    obtain_dep ⟨U,uh,read⟩ := range
    obtain_dep ⟨A,_,ua⟩ := m.graph.2.1 U uh
    have target := law (hp.bind_l arg) ca ρ ν move ts ua (fun z => (read z.val).trans
      (and_congr Iff.rfl ((Formula.satisfies_rename (ρ.push z) Fin.succ φ).trans
        (Formula.closed_env_l _ cp rfl)).symm)) ⟨y,yl⟩
    refine Iff.trans ((read x).trans (and_iff_right xt)).symm ?_
    refine (m.member_l xy ua).trans (target.trans ((and_iff_right ((m.member_l xy ts).mp xt)).trans ?_))
    exact (Formula.satisfies_rename (ν.push ⟨y,yl⟩) Fin.succ φ).trans
      (Formula.closed_env_l _ cp rfl)

end YesMetaZFC.SetTheory.InnerModel
