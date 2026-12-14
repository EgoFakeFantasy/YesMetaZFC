import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTableQuantifier

/-! # 外部附加谓词的逐种子 Σ₁ Łoś 与带参 Π₂ 保持

不从大模型外取量词见证函数，也不假设附加谓词在模型内本身成元素；
所需的色值是定义在同一坍塌图上的逐行解释。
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

theoremₛ Dj_colored_los_d.neg_l {n} {φ : Formula 1 n}
    (h : Dj_colored_los_d k src dst δ j G F φ) : Dj_colored_los_d k src dst δ j G F (.neg φ) := by
  intro ξ xd f hg η rep
  refine (h ξ xd f hg η rep).mono_l fun i t ρ e => ?_
  rw [Formula.satisfies_neg_iff,Formula.satisfies_neg_iff,t ρ e]

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc sub sk ug uid main

private theoremₛ dj_color_some_l {n} (s : Term n) (cs : s.weaken.freeSupport = [])
    {φ : Formula 1 (n+1)} (hp : Pr_delta_d φ) (cp : φ.FreeClosed)
    (child : Dj_colored_los_d k src dst δ j G F φ) :
    Dj_colored_los_d k src dst δ j G F (pr_some_m s φ) :=
  real.colored_exists_l Z (src := src) (dst := dst) pick trc sub sk ug uid main (.bounded (.conj (.member .newest s.weaken) hp))
    ⟨pr_mem_closed_l .newest s.weaken rfl cs,cp⟩ (real.colored_bool_l Z (src := src) (dst := dst) And
      (real.colored_mem_l Z (src := src) (dst := dst) .newest s.weaken rfl cs) child (fun _ => Formula.satisfies_conj_iff ..))

variable (tx : M.TransitiveSet X) (choice : Dj_choice_d κ L G) (color : Dj_table_color_d δ j G F R S)
include tx choice color

theoremₛ Dj_real_d.colored_delta_l {n} {φ : Formula 1 n} (hp : Pr_delta_d φ) (cp : φ.FreeClosed) :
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
  | some s h p => exact dj_color_some_l Z (src := src) (dst := dst) real pick trc sub sk ug uid main s cp.1.1.2 h cp.2 (p cp.2)
  | @all n s φ h p =>
    have ex := dj_color_some_l Z (src := src) (dst := dst) real pick trc sub sk ug uid main s cp.1.1.2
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

theoremₛ Dj_real_d.colored_sigma_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    Dj_colored_los_d k src dst δ j G F φ := by
  induction hp with
  | bounded d => exact real.colored_delta_l Z (src := src) (dst := dst) pick trc sub sk ug uid main tx choice color d cp
  | existsE h ih => exact real.colored_exists_l Z (src := src) (dst := dst) pick trc sub sk ug uid main h cp (ih cp)

theoremₛ Dj_real_d.colored_transfer_l :
    Spred_s1map_d I c E d V m src.1 dst.1 ∧ Dj_table_push_d k src dst m := by
  have rows : Dj_table_match_d k src dst κ δ G F := by
    intro n φ hp cp ξ xd h hg η rep
    exact real.realize_l Z (real.principal_l Z xd)
      (real.colored_delta_l Z (src := src) (dst := dst) pick trc sub sk ug uid main tx choice color hp cp ξ xd h hg η rep)
  exact ⟨rows.elementary_l Z real main,rows.push_l Z real main pick⟩

end YesMetaZFC.SetTheory.InnerModel
