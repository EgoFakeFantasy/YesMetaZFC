import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandTrace

/-! # 代表程序有解的内坐标

外索引的值域不必是 H 的元素。改取内域上确有见证的全部坐标，
用第一投影界把这份迹放回 H 本身。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable {G P ρ b : M.Domain}
variable (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
  (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
  (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
  (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
  (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
  (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
  (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

include hw oa lh src amen proj

theoremₛ Dj_sigma_pool_d.band_active_l (sp : Dj_sigma_pool_d k ω s c H U)
    (sr : M.mem s ρ) (sh : M.MemberSubset s H)
    {n : Nat} (r : Fin n → M.Domain) (ru : ∀ i, M.mem (r i) U)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ D, M.mem D H ∧ M.MemberSubset D s ∧ ∀ x, M.mem x s →
      (M.mem x D ↔ ∃ ξ : Env N n, (∀ i, Rd_entry_d x (ξ.bound i).val (r i)) ∧
        ∃ y, Formula.satisfies (ξ.push y) φ) := by
  have old : ∀ t, M.mem t H → M.MemberSubset t s → M.mem t H := fun _ th _ => th
  have test : Dj_table_trace_d k src s H U := sp.table_trace_l Z hw oa lh (low := src) amen proj sr old sh
  obtain_dep ⟨D,dh,ds,read⟩ := test r ru (Pr_sigma1_d.existsE hp) cp
  refine ⟨D,dh,ds,fun x xs => ?_⟩
  constructor
  · intro xd
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun i => ((sp _).mp (ru i)).1.2.1 x xs)
    let ξ : Env N n := ⟨fun i => ⟨a i,(ha i).1⟩,fun _ => ⟨x,sh x xs⟩⟩
    have vals : ∀ i, Rd_entry_d x (ξ.bound i).val (r i) := fun i => (ha i).2
    exact ⟨ξ,vals,(Formula.satisfies_exists_iff ..).mp ((read x xs ξ vals).mp xd)⟩
  · rintro ⟨ξ,v,y,sat⟩
    exact (read x xs ξ v).mpr ((Formula.satisfies_exists_iff ..).mpr ⟨y,sat⟩)

end YesMetaZFC.SetTheory.InnerModel
