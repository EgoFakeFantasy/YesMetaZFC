import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaTransfer

/-! # 常值图的 Σ₁ 反射与 Σ₂ 保持

对任意一组目标参数共同取坐标；已经在常值图像里的项逐一换成常值代表。
不把前驱层假定为满足收集的模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include real main

theoremₛ Dj_real_d.common_constant_l {n} (η : Env P n) :
    ∃ ξ, M.mem ξ δ ∧ ∃ h : Fin n → M.Domain, (∀ r, M.mem (h r) G) ∧
      (∀ r, Dj_realize_d F (h r) ξ (η.bound r).val) ∧
      ∀ r x, Rd_entry_d x (η.bound r).val m → Rs_const_d κ x (h r) := by
  obtain_dep ⟨ξ,xd,f,fg,rep⟩ := real.common_l Z (fun r => (η.bound r).val)
    (fun r => (η.bound r).property)
  have ex r : ∃ g, M.mem g G ∧ Dj_realize_d F g ξ (η.bound r).val ∧
      ∀ x, Rd_entry_d x (η.bound r).val m → Rs_const_d κ x g := by
    by_cases b : ∃ x, Rd_entry_d x (η.bound r).val m
    · obtain_dep ⟨x,read⟩ := b
      obtain_dep ⟨g,gg,con,_⟩ := ((main.2 _ _).mp read).2
      exact ⟨g,gg,real.const_at_l Z main xd gg con read,fun u hu =>
        ((real.principal_inj_l Z main).2 x u _ read hu) ▸ con⟩
    · exact ⟨f r,fg r,rep r,fun x hx => False.elim (b ⟨x,hx⟩)⟩
  obtain_dep ⟨h,hh⟩ := Classical.axiomOfChoice ex
  exact ⟨ξ,xd,h,fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2⟩

include lx choice sv in
theoremₛ Dj_real_d.sigma_reflect_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (η : Env P n) (yes : Formula.satisfies η φ) :
    ∃ ρ : Env N n, (∀ r x, Rd_entry_d x (η.bound r).val m → (ρ.bound r).val = x) ∧
      Formula.satisfies ρ φ := by
  induction hp with
  | bounded d =>
    obtain_dep ⟨ξ,xd,f,fg,rep,cs⟩ := real.common_constant_l Z main dst η
    obtain_dep ⟨i,ik,read⟩ := real.pred_row_l Z lx src choice main sv dst d cp xd f fg η rep
    have fn := fun r => real.functions _ (fg r)
    obtain_dep ⟨u,iu⟩ := dj_point_coords_l fn ik
    let ρ : Env N _ := ⟨fun r => ⟨u r,((fn r).bound_l (iu r)).2⟩,fun _ => Classical.choice N.nonempty⟩
    exact ⟨ρ,fun r x hx => (fn0_function_l k (fn r)).1.2 i (u r) x (iu r)
      (cs r x hx i ik),(read ρ iu).mpr yes⟩
  | @existsE n ψ hp ih =>
    obtain ⟨u,hu⟩ := (Formula.satisfies_exists_iff ..).mp yes
    obtain ⟨ρ,par,sat⟩ := ih cp (η.push u) hu
    let σ : Env N _ := ⟨fun r => ρ.bound r.succ,ρ.free⟩
    refine ⟨σ,fun r => par r.succ,(Formula.satisfies_exists_iff ..).mpr
      ⟨ρ.bound 0,(Formula.closed_env_l ψ cp (ρ := ρ) (η := σ.push (ρ.bound 0)) ?_).mp sat⟩⟩
    exact funext (Fin.cases rfl (fun _ => rfl))

include lx choice sv in
/-- 常值图的真 Σ₁ 初等性，包括从任意非平凡代表向下反射。 -/
theoremₛ Dj_real_d.pred_elementary_l :
    Spred_s1map_d I c E d V m src.1 dst.1 := by
  have h0 : Spred_s0map_d I c E d V m src.1 dst.1 := by
    refine ⟨real.principal_inj_l Z main,?_⟩
    intro n p cp hp ρ η par
    obtain ⟨f,d,e,read⟩ := dj_predicate_delta_l k hp cp
    exact (read src (ja_value_trans_l K lx) ρ).symm.trans
      ((real.principal_delta_l Z main choice d e ((pr_env_l I (hs := src) ρ).push R)
        ((pr_env_l I (hs := dst) η).push S) (Fin.cases sv par)).trans (read dst (real.trans_l Z) η))
  refine ⟨h0.inject,?_⟩
  intro n p cp hp ρ η par
  refine ⟨h0.sigma1_forward_l I hp cp ρ η par,fun h => ?_⟩
  obtain ⟨σ,same,ok⟩ := real.sigma_reflect_l Z lx src choice main sv dst hp cp η h
  exact (Formula.closed_env_l _ cp (ρ := σ) (funext fun i => Subtype.ext (same i _ (par i)))).mp ok

include lx choice sv hw oa pool sub in
/-- 一层任意长的全称变量后接 Σ₁ 真值：逐原参数的 Π₂ 保持、反射。 -/
theoremₛ Dj_real_d.pred_all_l {n l} {φ : Formula 1 (n+l)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (u : Fin n → N.Domain) (v : Fin n → P.Domain) (par : ∀ i, Rd_entry_d (u i).val (v i).val m) :
    (∀ ρ : Env N (n+l), (∀ i, ρ.bound (Fin.castAdd l i) = u i) → Formula.satisfies ρ φ) ↔
    (∀ η : Env P (n+l), (∀ i, η.bound (Fin.castAdd l i) = v i) → Formula.satisfies η φ) := by
  constructor
  · intro all η eq
    obtain_dep ⟨ξ,xd,f,fg,rep,cs⟩ := real.common_constant_l Z main dst η
    refine real.sigma_total_l Z hw oa lx src pool sub choice main sv dst hp cp xd f fg η rep ?_
    intro i ik
    have fn := fun r => real.functions _ (fg r)
    obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn ik
    let ρ : Env N (n+l) := ⟨fun r => ⟨e r,((fn r).bound_l (ie r)).2⟩,fun _ => Classical.choice N.nonempty⟩
    refine ⟨ρ,ie,all ρ (fun r => Subtype.ext ?_)⟩
    have con := cs (Fin.castAdd l r) (u r).val (by rw [eq];exact par r)
    exact (fn0_function_l k (fn (Fin.castAdd l r))).1.2 i _ _ (ie _) (con i ik)
  · intro all ρ eq
    have take r : ∃ x : P.Domain, Rd_entry_d (ρ.bound r).val x.val m := by
      obtain_dep ⟨a,aT,ha⟩ := main.1.2.1 _ (ρ.bound r).property
      exact ⟨⟨a,aT⟩,ha⟩
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice take
    let η : Env P (n+l) := ⟨x,fun _ => Classical.choice P.nonempty⟩
    refine ((real.pred_elementary_l Z lx src choice main sv dst).source _ cp hp ρ η hx).mpr
      (all η (fun r => Subtype.ext ?_))
    have pt := hx (Fin.castAdd l r)
    rw [eq] at pt
    exact (fn0_function_l k main.1).1.2 _ _ _ pt (par r)

end YesMetaZFC.SetTheory.InnerModel
