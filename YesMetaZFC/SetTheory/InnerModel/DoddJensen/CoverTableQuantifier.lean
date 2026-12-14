import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTablePick

/-! # 附加谓词的存在量词

若目标见证换了种子，则先共同投影再把原行的反例集拉回。
若目标无见证，使用由真值集守卫的部分选取。两边都不要求
谓词作为一个整体属于域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc sub sk ug uid main

theoremₛ Dj_real_d.colored_exists_l {n} {φ : Formula 1 (n+1)}
    (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (step : Dj_colored_los_d k src dst δ j G F φ) :
    Dj_colored_los_d k src dst δ j G F (.existsE φ) := by
  intro ξ xd h hg η rep
  have one {ξ} (xd : M.mem ξ δ) {h : Fin n → M.Domain} (hg : ∀ r, M.mem (h r) G)
      (rep : ∀ r, Dj_realize_d F (h r) ξ (η.bound r).val) {g} (gg : M.mem g G) (z : P.Domain)
      (gz : Dj_realize_d F g ξ z.val) :=
    step ξ xd (Fin.cases g h) (Fin.cases gg hg) (η.push z) (Fin.cases gz rep)
  by_cases hit : Formula.satisfies η (.existsE φ)
  · obtain ⟨z,hz⟩ := (Formula.satisfies_exists_iff ..).mp hit
    obtain_dep ⟨y,yz⟩ := real.onto_l Z z.property
    obtain_dep ⟨J,jl,jk,test⟩ := trc h hg (.existsE hp) cp
    have cut i : M.mem i J ↔ M.mem i κ ∧ M.mem i J := ⟨fun t => ⟨jk _ t,t⟩,And.right⟩
    suffices yes : Dj_at_seed_d j ξ (fun i => M.mem i J) by
      exact yes.mono_l fun i ij ρ e => iff_of_true ((test i (jk _ ij) ρ e).mp ij) hit
    apply (real.dichotomy_l Z xd jl cut).resolve_right
    intro no
    obtain_dep ⟨ζ,a,b,zd,xa,yb⟩ := real.joint xd y.index
    obtain_dep ⟨f,hf,val,read⟩ := real.args_l Z (ρ := pr_env_l I (hs := dst) η) zd xd xa hg rep
    obtain_dep ⟨g,gg,_,gz⟩ := real.reindex_l Z zd y.index yb y.member yz
    obtain_dep ⟨i,⟨l,il,miss⟩,use⟩ := real.realize_l Z (real.pull_l Z zd xa no)
      (one zd hf val gg z gz)
    have ik := (xa.1.bound_l il).1
    obtain_dep ⟨w,wx,iw⟩ := (real.functions _ gg).2.1 i ik
    obtain ⟨ρ,e⟩ := real.env_l Z (src := src) f hf ik
    exact miss ((test l (xa.1.bound_l il).2 ρ (fun r => (read i l il r _).mp (e r))).mpr
      ((Formula.satisfies_exists_iff ..).mpr
        ⟨⟨w,wx⟩,(use (ρ.push ⟨w,wx⟩) (Fin.cases iw e)).mpr hz⟩))
  · obtain_dep ⟨g,gg,sel⟩ := real.partial_pick_l Z (src := src) pick trc sub sk ug uid main hp cp h hg
    obtain_dep ⟨v,vt,gv⟩ := real.value_l Z ⟨g,ξ,gg,xd⟩
    refine (real.inter_l Z (real.principal_l Z xd)
      (one xd hg rep gg ⟨v,vt⟩ gv)).mono_l fun i hi ρ e => iff_of_false (fun yes => ?_) hit
    obtain ⟨w,iw,sat⟩ := sel i hi.1 ρ e yes
    exact hit ((Formula.satisfies_exists_iff ..).mpr
      ⟨⟨v,vt⟩,(hi.2 (ρ.push w) (Fin.cases iw e)).mp sat⟩)

end YesMetaZFC.SetTheory.InnerModel
