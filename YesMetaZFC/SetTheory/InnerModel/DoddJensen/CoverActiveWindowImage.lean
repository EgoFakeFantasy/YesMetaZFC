import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveWindowSet

/-! # 确定被收集的整个窗口之像

下界用旧图的共尾性；上界只搬运有界容器证书，再从目标层
逐项取回编号域小码。不假定目标传递层的全体元素都在 K。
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

theoremₛ Dj_bounded_map_d.window_image_l {m r} (hw : M.IsOmega ω)
    (s : Dj_bounded_map_d H T m) (level : Ra_level_d W T)
    (oa : M.IsOrdinal α) (ab : M.mem α β) (move : Rd_entry_d ν α m)
    (low : ∀ x, M.mem x T → Ra_bounded_d α x → Dj_core_d k ω x)
    (target : Dj_region_d k ω β F) (co : Ra_cofinal_d F r) (dom : Fn0_d E F r)
    (same : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m)
    (tr : M.TransitiveSet E) (eh : M.mem E H)
    (box : ∀ x, M.mem x E → ∃ A f, M.mem A E ∧ M.mem f E ∧
      M.TransitiveSet A ∧ M.mem x A ∧ M.IsSetInjectionFromTo I f A ν) :
    Rd_entry_d E F m := by
  obtain_dep ⟨E',et,ee⟩ := s.graph.2.1 E eh
  have te : M.TransitiveSet E' := by
    let ψ := Formula.isTransitive (.newest : Term 1)
    have eq := s.delta (φ := ψ) (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
      ⟨fun _ => E,fun _ => E⟩ ⟨fun _ => E',fun _ => E'⟩ (fun _ => ee)
    simp only [ψ,Formula.satisfies_isTransitive_iff] at eq
    exact eq.mp tr
  let φ : Formula 1 2 := Formula.forallMem .newest (Formula.existsMem (.bound 1)
    (.conj (Formula.isTransitive .newest) (.conj (.mem (.bound 1) .newest)
      (Formula.existsMem (.bound 2) (co_inj0_m (.bound 1) (.bound 4) .newest)))))
  have d : φ.IsDelta0 := .forallMem _ (.existsMem _ (.conj (Formula.isTransitive_delta0 _)
    (.conj (.mem ..) (.existsMem _ (co_inj0_delta_l ..)))))
  let ρ (A z : M.Domain) : Env M 2 := ⟨Fin.cases A (fun _ => z),fun _ => z⟩
  have law A z : Formula.satisfies (ρ A z) φ ↔ ∀ x, M.mem x A →
      ∃ B, M.mem B A ∧ M.TransitiveSet B ∧ M.mem x B ∧
        ∃ f, M.mem f A ∧ M.IsSetInjectionFromTo I f B z := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
      Formula.satisfies_mem_iff,co_inj0_sat_l Z.1,co_inj0_iff_l k]
    rfl
  have hit : Formula.satisfies (ρ E ν) φ := by
    refine (law E ν).mpr ?_
    intro x xe
    obtain_dep ⟨A',f',ae,fe,ta,xa,inj⟩ := box x xe
    exact ⟨A',ae,ta,xa,f',fe,inj⟩
  have read := (law E' α).mp ((s.delta d (by
      simp -implicitDefEqProofs [φ]
      exact ⟨Formula.isTransitive_freeClosed _ rfl,⟨rfl,rfl⟩,by simp -implicitDefEqProofs⟩)
    (ρ E ν) (ρ E' α) (Fin.cases ee (fun _ => move))).mp hit)
  obtain_dep ⟨a,ord,lt⟩ := level
  have eq : E' = F := Z.1.eq_of_same_members E' F fun y => by
    constructor
    · intro ye
      obtain_dep ⟨A',ae,ta,ya,f',fe,inj⟩ := read y ye
      exact (target y).mpr ⟨A',α,ab,ta,ya,dj_active_number_l Z hw ord lt oa low
        ta (s.target E' et A' ae) (s.target E' et f' fe) inj⟩
    · intro yf
      obtain_dep ⟨x,z,xz,yz⟩ := co y yf
      exact te z ((s.member_l (same x z xz) ee).mp (dom.bound_l xz).1) y yz
  exact eq ▸ ee

end YesMetaZFC.SetTheory.InnerModel
