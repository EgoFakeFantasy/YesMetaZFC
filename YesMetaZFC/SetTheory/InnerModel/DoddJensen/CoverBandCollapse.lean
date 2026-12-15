import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandProbe

/-! # 外部编号和混合代表在实际坍塌中读回同一个传递集 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G m : M.Domain}

theoremₛ Dj_real_d.band_collapse_l (s : Dj_real_d k κ E δ δ F j H G T L)
    (main : Dj_principal_d κ δ H G T L m) (choice : Dj_choice_d κ E G)
    (ta : M.TransitiveSet a) (aa : Rd_entry_d a A j) (ab : Rd_entry_d a B m)
    (fg : M.mem f G) (ee : Rd_entry_d f g j)
    (fe : Fn0_d κ a f) (onto : ∀ x, M.mem x a → ∃ i, M.mem i κ ∧ Rd_entry_d i x f) :
    A = B ∧ ∀ ξ, M.mem ξ δ → ∀ x, Rd_entry_d ξ x g ↔ Dj_realize_d L f ξ x := by
  obtain ⟨ft,sur⟩ := s.band_maps_l Z aa ee fe onto
  have compare {ξ ζ x y u v} (ix : Rd_entry_d ξ x g) (ly : Rd_entry_d ζ y g)
      (iu : Dj_realize_d L f ξ u) (lv : Dj_realize_d L f ζ v) :
      (x = y ↔ u = v) ∧ (M.mem x y ↔ M.mem u v) := by
    let q : Dj_term_m G δ := ⟨f,ξ,fg,(ft.bound_l ix).1⟩
    let r : Dj_term_m G δ := ⟨f,ζ,fg,(ft.bound_l ly).1⟩
    constructor
    · let p : Formula 1 8 := Formula.extensionalEq (.bound 1) .newest
      have test := s.band_probe_l Z aa ee fe ft (s.equal _ _ fg fg)
        (p := p) (.atom ..) ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
        (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..) ix ly
      exact test.symm.trans (s.eq_l Z (x := q) (y := r) iu lv).symm
    · let p : Formula 1 8 := .mem (.bound 1) .newest
      have test := s.band_probe_l Z aa ee fe ft (s.member _ _ fg fg)
        (p := p) (.mem ..) ⟨rfl,rfl⟩ (fun _ => Formula.satisfies_mem_iff ..) ix ly
      exact test.symm.trans (s.member_l Z (x := q) (y := r) iu lv).symm
  have inside {ξ x} (xd : M.mem ξ δ) (v : Dj_realize_d L f ξ x) : M.mem x B :=
    s.band_inside_l Z main (x := ⟨f,ξ,fg,xd⟩) v ab fe
  obtainₛ h, fn, spec := ⟪x ∈ A ↦ u ∈ B | u ∈ B ∧ ∃ ξ, ξ ∈ δ ∧ rd_entry0_sat_l(ξ,x,g) ∧
    Dj_realize_d(L,f,ξ,u)⟫ using I
  case total =>
    intro x xa
    obtain_dep ⟨ξ,xd,ix⟩ := sur x xa
    obtain_dep ⟨u,_,iu⟩ := s.value_l Z ⟨f,ξ,fg,xd⟩
    exact ⟨u,inside xd iu,ξ,xd,ix,iu⟩
  case unique =>
    rintro x _ u v ⟨_,ξ,_,ix,iu⟩ ⟨_,ζ,_,lx,lv⟩
    exact (compare ix lx iu lv).1.mp rfl
  have col : Mc_map_d A B h := by
    refine ⟨fn0_of_function_l k fn,fun u ub => ?_,?_⟩
    · obtain_dep ⟨ξ,xd,iu⟩ := s.band_cover_l Z main fg onto ab ub
      obtain_dep ⟨x,xa,ix⟩ := ft.2.1 ξ xd
      exact ⟨x,(spec x u).mpr ⟨xa,ub,ξ,xd,ix,iu⟩⟩
    intro x y u v xu yv
    obtain_dep ⟨_,_,ξ,_,ix,iu⟩ := (spec x u).mp xu
    obtain_dep ⟨_,_,ζ,_,ly,lv⟩ := (spec y v).mp yv
    exact (compare ix ly iu lv).2
  let p := Formula.isTransitive (.newest : Term 1)
  have cl : p.FreeClosed := by simp -implicitDefEqProofs [p]
  let env (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have yes : Formula.satisfies (env a) p := (Formula.satisfies_isTransitive_iff ..).mpr ta
  have trA : M.TransitiveSet A := (Formula.satisfies_isTransitive_iff ..).mp
    ((s.delta (p := p) (Formula.isTransitive_delta0 _) cl (env a) (env A) (fun _ => aa)).mp yes)
  have trB : M.TransitiveSet B := (Formula.satisfies_isTransitive_iff ..).mp
    ((s.principal_delta_l Z main choice (φ := p) (Formula.isTransitive_delta0 _)
      cl (env a) (env B) (fun _ => ab)).mp yes)
  have same x u (xu : Rd_entry_d x u h) : x = u :=
    mc_fixed_transitive_l K trA (fun _ h => h) (fn.input_mem_of_pairMember xu)
      (col.canonical_l K trB xu)
  constructor
  · apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro hi
      obtain_dep ⟨u,ub,iu⟩ := fn.2.2 i hi
      exact (same i u iu).symm ▸ ub
    · intro ib
      obtain_dep ⟨x,xi⟩ := col.onto i ib
      exact same x i xi ▸ fn.input_mem_of_pairMember xi
  · intro ξ xd x
    obtain_dep ⟨y,ya,iy⟩ := ft.2.1 ξ xd
    have eq {u} (iu : Dj_realize_d L f ξ u) : y = u :=
      same y u ((spec y u).mpr ⟨ya,inside xd iu,ξ,xd,iy,iu⟩)
    constructor
    · intro ix
      obtain_dep ⟨u,_,iu⟩ := s.value_l Z ⟨f,ξ,fg,xd⟩
      have ex := (fn0_function_l k ft).1.2 ξ x y ix iy
      exact (ex.trans (eq iu)).symm ▸ iu
    · intro ix
      exact eq ix ▸ iy

end YesMetaZFC.SetTheory.InnerModel
