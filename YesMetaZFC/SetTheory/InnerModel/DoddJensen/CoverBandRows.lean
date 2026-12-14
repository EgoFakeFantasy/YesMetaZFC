import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandSelection

/-! # 存在量词的真值由内域条件选值担保

沿 CoverActiveRows 的换坐标论证，去掉对任一 E 中 κ-子集的逆向收录，
只调用内支撑上的实际条件选值。目标谓词颜色须已在同一坍塌上给定。 -/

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

variable (part : Dj_band_select_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
include real part trc

theoremₛ Dj_real_d.band_exists_l {n} {φ : Formula 1 (n+1)}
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
  · obtain_dep ⟨g,gg,sel⟩ := part hp cp h hg
    obtain_dep ⟨v,vt,gv⟩ := real.value_l Z ⟨g,ξ,gg,xd⟩
    refine (real.inter_l Z (real.principal_l Z xd)
      (one xd hg rep gg ⟨v,vt⟩ gv)).mono_l fun i hi ρ e => iff_of_false (fun yes => ?_) hit
    obtain ⟨w,iw,sat⟩ := sel i hi.1 ρ e yes
    exact hit ((Formula.satisfies_exists_iff ..).mpr
      ⟨⟨v,vt⟩,(hi.2 (ρ.push w) (Fin.cases iw e)).mp sat⟩)

private theoremₛ dj_band_some_l {n} (s : Term n) (cs : s.weaken.freeSupport = [])
    {φ : Formula 1 (n+1)} (hp : Pr_delta_d φ) (cp : φ.FreeClosed)
    (child : Dj_colored_los_d k src dst δ j G F φ) :
    Dj_colored_los_d k src dst δ j G F (pr_some_m s φ) :=
  real.band_exists_l Z (src := src) (dst := dst) part trc (.bounded (.conj (.member .newest s.weaken) hp))
    ⟨pr_mem_closed_l .newest s.weaken rfl cs,cp⟩ (real.colored_bool_l Z (src := src) (dst := dst) And
      (real.colored_mem_l Z (src := src) (dst := dst) .newest s.weaken rfl cs) child (fun _ => Formula.satisfies_conj_iff ..))

variable (tx : M.TransitiveSet X) (choice : Dj_choice_d κ L G) (color : Dj_table_color_d δ j G F R S)
include tx choice color

theoremₛ Dj_real_d.band_delta_l {n} {φ : Formula 1 n} (hp : Pr_delta_d φ) (cp : φ.FreeClosed) :
    Dj_colored_los_d k src dst δ j G F φ := by
  induction hp with
  | pure h => exact real.colored_pure_l Z (src := src) (dst := dst) choice tx h (pr_base_closed_inv_l _ cp)
  | predicate s =>
    cases s with
    | free => cases cp.1
    | bound a =>
      intro ξ xd h hg η rep
      have ok : Dj_at_seed_d j ξ fun i => ∀ x, Rd_entry_d i x (h a) →
          (M.mem x R ↔ M.mem (η.bound a).val S) := color _ (hg a) _ xd _ (rep a)
      refine ok.mono_l fun i good ρ e => ?_
      rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
      exact (spred_read_l I k src (ρ.bound a).val (ρ.bound a).val).1.trans
        ((good _ (e a)).trans (spred_read_l I k dst (η.bound a).val (η.bound a).val).1.symm)
  | member s t => exact real.colored_mem_l Z (src := src) (dst := dst) s t cp.1.1 cp.1.2
  | neg _ p => exact Dj_colored_los_d.neg_l Z (src := src) (dst := dst) (p cp)
  | conj _ _ p q =>
    exact real.colored_bool_l Z (src := src) (dst := dst) And (p cp.1) (q cp.2)
      (fun _ => Formula.satisfies_conj_iff ..)
  | disj _ _ p q =>
    exact real.colored_bool_l Z (src := src) (dst := dst) Or (p cp.1) (q cp.2)
      (fun _ => Formula.satisfies_disj_iff ..)
  | imp _ _ p q =>
    exact real.colored_bool_l Z (src := src) (dst := dst) (fun x y => x → y) (p cp.1) (q cp.2)
      (fun _ => Formula.satisfies_imp_iff ..)
  | iff _ _ p q =>
    exact real.colored_bool_l Z (src := src) (dst := dst) Iff (p cp.1) (q cp.2)
      (fun _ => Formula.satisfies_iff_iff ..)
  | some s h p => exact dj_band_some_l Z (src := src) (dst := dst) real part trc s cp.1.1.2 h cp.2 (p cp.2)
  | @all n s φ h p =>
    have ex := dj_band_some_l Z (src := src) (dst := dst) real part trc s cp.1.1.2
      (.neg h) cp.2 (Dj_colored_los_d.neg_l Z (src := src) (dst := dst) (p cp.2))
    have law {D : Structure.{u}} (ρ : Env D n) :
        Formula.satisfies ρ (pr_all_m s φ) ↔ ¬ Formula.satisfies ρ (pr_some_m s (.neg φ)) := by
      classical
      simp only [pr_all_m,pr_some_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
        Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
        not_exists,not_and,Classical.not_not]
    intro ξ xd f hg η rep
    refine (ex ξ xd f hg η rep).mono_l fun i t ρ e => ?_
    rw [law ρ,law η,t ρ e]


theoremₛ Dj_real_d.band_sigma_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    Dj_colored_los_d k src dst δ j G F φ := by
  induction hp with
  | bounded d => exact real.band_delta_l Z (src := src) (dst := dst) part trc tx choice color d cp
  | existsE h ih => exact real.band_exists_l Z (src := src) (dst := dst) part trc h cp (ih cp)

theoremₛ Dj_real_d.band_rows_l : Dj_table_match_d k src dst κ δ G F := by
  intro n φ hp cp ξ xd h hg η rep
  exact real.realize_l Z (real.principal_l Z xd)
    (real.band_delta_l Z (src := src) (dst := dst) part trc tx choice color hp cp ξ xd h hg η rep)

theoremₛ Dj_real_d.band_transfer_l (pick : Dj_table_uniform_d k src κ G)
    (main : Dj_principal_d κ δ X G T F m) :
    Spred_s1map_d I c E d V m src.1 dst.1 ∧ Dj_table_push_d k src dst m := by
  have rows : Dj_table_match_d k src dst κ δ G F :=
    real.band_rows_l Z (src := src) (dst := dst) part trc tx choice color
  exact ⟨rows.elementary_l Z real main,rows.push_l Z real main pick⟩

end YesMetaZFC.SetTheory.InnerModel
