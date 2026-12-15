import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandSurject

/-! # 只由常值成员及两列矩阵计算满像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G m : M.Domain}
variable (s : Dj_real_d k κ E δ δ A j H G T F) (main : Dj_principal_d κ δ H G T F m)
include s main

theoremₛ Dj_real_d.band_inside_l {t B B' : M.Domain} {x : Dj_term_m G δ}
    (xt : x.value F t) (bb : Rd_entry_d B B' m) (fn : Fn0_d κ B x.fn) : M.mem t B' := by
  obtain_dep ⟨g,gg,con,_⟩ := ((main.2 B B').mp bb).2
  have gb := s.const_at_l Z main x.index gg con bb
  let y : Dj_term_m G δ := ⟨g,x.pt,gg,x.index⟩
  apply (s.member_l Z xt (y := y) gb).mpr
  obtain_dep ⟨ζ,p,q,zd,xp,yq⟩ := s.joint x.index x.index
  apply (s.test_l Z zd xp yq (s.member _ _ x.member gg)).mpr
  refine (s.principal_l Z zd).mono_l fun _ _ i a hi ha => ?_
  obtain_dep ⟨u,ub,iu⟩ := fn.2.1 i (xp.1.bound_l hi).2
  exact ⟨u,B,iu,con a (yq.1.bound_l ha).2,ub⟩

theoremₛ Dj_real_d.band_cover_l (hg : M.mem f G)
    (onto : ∀ x, M.mem x a → ∃ i, M.mem i κ ∧ Rd_entry_d i x f) {v u} (kv : Rd_entry_d a v m) (uv : M.mem u v) :
    ∃ ξ, M.mem ξ δ ∧ Dj_realize_d F f ξ u := by
  obtain_dep ⟨_,h,hh,con,η,yd,yv⟩ := (main.2 a v).mp kv
  let y : Dj_term_m G δ := ⟨h,η,hh,yd⟩
  obtain_dep ⟨x,xu⟩ := s.onto_l Z (s.trans_l Z _ (main.1.bound_l kv).2 _ uv)
  obtain_dep ⟨D,dl,graph⟩ := s.equal _ _ x.member hg
  obtain_dep ⟨J,_,dj⟩ := s.inject.1.2.2 _ dl
  obtain_dep ⟨B,W,bw,xy,test⟩ := (s.member_l Z xu (y := y) yv).mp uv
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
      (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 5)))))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ i, M.mem i a → ∀ l, M.mem l a → Rd_entry_d i l b → ∃ z, M.mem z a ∧ Rd_entry_d i z c := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have pos := (read κ B D).mpr (by
    intro i ik l lk il
    obtain_dep ⟨w,b,iw,lb,wb⟩ := test i ik l lk il
    have wa : M.mem w a := (fn0_function_l k (s.functions _ hh)).1.2 l b a lb (con l lk) ▸ wb
    obtain_dep ⟨r,rk,rw⟩ := onto w wa
    exact ⟨r,rk,(graph i ik r rk).mpr ⟨w,w,iw,rw,rfl⟩⟩)
  have abs := s.delta (p := φ) (.forallMem _ (.forallMem _ (.imp
    (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ B D) (ρ δ W J)
    (Fin.cases s.move (Fin.cases bw (fun _ => dj)))
  obtain_dep ⟨ξ,xd,hit⟩ := (read δ W J).mp (abs.mp pos) x.pt x.index η yd xy
  let z : Dj_term_m G δ := ⟨f,ξ,hg,xd⟩
  obtain_dep ⟨w,_,zw⟩ := s.value_l Z z
  have same : x.test z κ j Eq := (s.read_l Z x.index xd dj graph).mpr hit
  exact ⟨ξ,xd,((s.eq_l Z xu zw).mpr same).symm ▸ zw⟩

end YesMetaZFC.SetTheory.InnerModel
