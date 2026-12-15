import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRowBelow

/-! # 限制实际坍塌图，保留每一个低行的值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G C : M.Domain}
variable (real : Dj_real_d k κ E δ δ F j C U T L)
  (tr : M.TransitiveSet H)
  (sub : M.MemberSubset G U)
  (low : ∀ g, M.mem g G → Fn0_d κ H g)
  (crop : ∀ f, M.mem f U →
    ∃ g, M.mem g G ∧ ∀ i y, Rd_entry_d i y f → M.mem y H → Rd_entry_d i y g)

include real tr sub low crop


theoremₛ Dj_real_d.band_row_raw_l :
    ∃ V W, Dj_ext_raw_d k κ δ j G V W ∧ M.MemberSubset V T ∧
      ∀ g, M.mem g G → ∀ ξ, M.mem ξ δ → ∀ x,
        (Dj_realize_d W g ξ x ↔ Dj_realize_d L g ξ x) := by
  obtain_dep ⟨_,_,prod,_,col⟩ := real.raw
  obtainₛ B, sq := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, edge := ⟪p,q ∈ B | Dj_ext_edge_d(κ,j,p,q)⟫ using I
  obtainₛ V, ran := ⟪x ∈ T | ∃ p ∈ B, rd_entry0_sat_l(p,x,L)⟫
  have full p (pb : M.mem p B) : ∃ x, M.mem x V ∧ Rd_entry_d p x L := by
    obtain_dep ⟨g,gg,ξ,xd,tag⟩ := (sq p).mp pb
    obtain_dep ⟨x,xt,px⟩ := col.function.2.1 p ((prod p).mpr ⟨g,sub _ gg,ξ,xd,tag⟩)
    exact ⟨x,(ran x).mpr ⟨xt,p,pb,px⟩,px⟩
  obtainₛ W, wf, read := ⟪p ∈ B ↦ x ∈ V | x ∈ V ∧ rd_entry0_sat_l(p,x,L)⟫ using I
  case unique => exact fun p _ x y a b => (fn0_function_l k col.function).1.2 p x y a.2 b.2
  have hit p (pb : M.mem p B) x (px : Rd_entry_d p x L) : M.mem x V :=
    (ran x).mpr ⟨(col.function.bound_l px).2,p,pb,px⟩
  have bridge g (gg : M.mem g G) ξ (xd : M.mem ξ δ) x :
      Dj_realize_d W g ξ x ↔ Dj_realize_d L g ξ x := by
    constructor
    · rintro ⟨p,tag,px⟩
      exact ⟨p,tag,((read p x).mp px).2.2⟩
    rintro ⟨p,tag,px⟩
    have pb := (sq p).mpr ⟨g,gg,ξ,xd,tag⟩
    exact ⟨p,tag,(read p x).mpr ⟨pb,hit p pb x px,px⟩⟩
  have down p (pb : M.mem p B) x (px : Rd_entry_d p x L) y (yx : M.mem y x) :
      ∃ q, M.mem q B ∧ Rd_entry_d q p R ∧ Rd_entry_d q y W := by
    obtain_dep ⟨g,gg,ξ,xd,tag⟩ := (sq p).mp pb
    obtain_dep ⟨f,ζ,fg,zd,q,tag',qy⟩ :=
      real.band_row_below_l Z tr sub low crop gg xd ⟨p,tag,px⟩ yx
    let a : Dj_term_m U δ := ⟨f,ζ,sub _ fg,zd⟩
    let b : Dj_term_m U δ := ⟨g,ξ,sub _ gg,xd⟩
    have test := (real.member_l Z (x := a) (y := b) ⟨q,tag',qy⟩ ⟨p,tag,px⟩).mp yx
    have qb := (sq q).mpr ⟨f,fg,ζ,zd,tag'⟩
    exact ⟨q,qb,(edge q p).mpr ⟨qb,pb,(Dj_term_m.test_iff_l (x:=a) (y:=b) tag' tag).mpr test⟩,
      (read q y).mpr ⟨qb,hit q qb y qy,qy⟩⟩
  refine ⟨V,W,⟨B,R,sq,edge,?_,fn0_of_function_l k wf,?_,?_⟩,
    fun x xv => ((ran x).mp xv).1,bridge⟩
  · intro x xv y yx
    obtain_dep ⟨_,p,pb,px⟩ := (ran x).mp xv
    obtain_dep ⟨q,_,_,qy⟩ := down p pb x px y yx
    exact wf.output_mem_of_pairMember qy
  · intro x xv
    obtain_dep ⟨_,p,pb,px⟩ := (ran x).mp xv
    exact ⟨p,pb,(read p x).mpr ⟨pb,xv,px⟩⟩
  intro p pb x _ px y _
  have xp := ((read p x).mp px).2.2
  refine ⟨down p pb x xp y,?_⟩
  rintro ⟨q,qb,qp,qy⟩
  obtain_dep ⟨g,gg,ξ,xd,tag⟩ := (sq p).mp pb
  obtain_dep ⟨f,fg,ζ,zd,tag'⟩ := (sq q).mp qb
  let a : Dj_term_m U δ := ⟨f,ζ,sub _ fg,zd⟩
  let b : Dj_term_m U δ := ⟨g,ξ,sub _ gg,xd⟩
  have test := (Dj_term_m.test_iff_l (x:=a) (y:=b) tag' tag).mp ((edge q p).mp qp).2.2
  exact (real.member_l Z (x:=a) (y:=b) ⟨q,tag',((read q y).mp qy).2.2⟩ ⟨p,tag,xp⟩).mpr test

end YesMetaZFC.SetTheory.InnerModel
