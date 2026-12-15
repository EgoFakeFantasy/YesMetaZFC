import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandCollapse

/-! # 混合长幂的主图在 η 以下与原图逐点一致 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P m : M.Domain}

theoremₛ Dj_band_pool_d.band_small_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lh : Ja_value_d A α H) (src : Spred_d I c H P R) (amen : Ra_closed_d P H)
    (ah : M.mem A H) (pool : Dj_band_pool_d k ω κ η c H E G)
    (se : M.mem s η) (sh : M.MemberSubset s H) (fe : M.mem f E) (ff : Fn0_d κ s f) :
    M.mem f G := by
  obtain_dep ⟨U,sp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := s) (c := c) (X := H)
  let p : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
  have dd : p.IsDelta0 := .atom ..
  have closed : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  obtain_dep ⟨g,gu,res⟩ := sp.amen_witness_l Z hw oa lh src amen ah sh
    (P := fun i a => i.val = a.val)
    ((dj_amen_pure_l Z lh src dd closed).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    (fun i _ => ⟨i,rfl⟩)
  obtain ⟨fv,rep⟩ := (sp g).mp gu
  have fh : Fn0_d κ H f := ff.retarget_l (fun _ _ ix => sh _ (ff.bound_l ix).2)
  refine (pool f).mpr ⟨fh,s,se,f,fe,g,ff,fv,rep,fh,fun i ik => ?_⟩
  obtain_dep ⟨x,xs,ix⟩ := ff.2.1 i ik
  obtain_dep ⟨y,yh,xy⟩ := fv.2.1 x xs
  have eq : x = y := res ⟨x,sh x xs⟩ ⟨y,yh⟩ xy
  exact ⟨x,xs,x,sh x xs,ix,eq.symm ▸ xy,ix⟩

theoremₛ Dj_real_d.band_ordinal_l (hw : M.IsOmega ω) (oe : M.IsOrdinal η)
    (lx : Ja_value_d A η X) (xe : M.MemberSubset X E) (xh : M.MemberSubset X H)
    (oa : M.IsOrdinal α) (lh : Ja_value_d A α H) (src : Spred_d I c H P R)
    (amen : Ra_closed_d P H) (ah : M.mem A H)
    (pool : Dj_band_pool_d k ω κ η c H E G) (real : Dj_real_d k κ E δ δ F j H G T L)
    (main : Dj_principal_d κ δ H G T L m) (choice : Dj_choice_d κ E G)
    (num : ∀ s, M.mem s η → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f s κ)
    (se : M.mem s η) (su : Rd_entry_d s u j) : Rd_entry_d s u m := by
  have sx := ja_value_ordinals_l K oe lx s se
  obtain_dep ⟨v,_,sv⟩ := main.1.2.1 s (xh s sx)
  suffices u = v from this.symm ▸ sv
  by_cases ne : ∃ x, M.mem x s
  · obtain_dep ⟨f,fe,inj⟩ := num s se
    obtain_dep ⟨e,ee,fn,onto⟩ := real.band_surject_l Z oe lx xe
      (real.inject.1.input_mem_of_pairMember real.move) sx ne fe inj
    obtain_dep ⟨g,_,eg⟩ := real.inject.1.2.2 e ee
    have sh : M.MemberSubset s H := ja_value_trans_l K lh s (xh s sx)
    have ge := pool.band_small_l Z hw oa lh src amen ah se sh ee fn
    exact (real.band_collapse_l Z main choice (oe.mem se).transitive su sv ge eg fn onto).1
  let p : Formula 1 1 := Formula.forallMem .newest .falsum
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have test x : Formula.satisfies (ρ x) p ↔ ∀ a, ¬M.mem a x := by
    simp only [p,Formula.satisfies_forallMem_iff,Formula.satisfies_falsum_iff]
    rfl
  have dp : p.IsDelta0 := .forallMem _ .falsum
  have cp : p.FreeClosed := by simp -implicitDefEqProofs [p, Definitional.Formula.FreeClosed]
  have yes := (test s).mpr fun a h => ne ⟨a,h⟩
  have eu := (test u).mp ((real.delta dp cp (ρ s) (ρ u) (fun _ => su)).mp yes)
  have ev := (test v).mp ((real.principal_delta_l Z main choice dp cp (ρ s) (ρ v) (fun _ => sv)).mp yes)
  exact Z.1.eq_of_same_members _ _ fun a => ⟨fun h => (eu a h).elim,fun h => (ev a h).elim⟩

end YesMetaZFC.SetTheory.InnerModel
