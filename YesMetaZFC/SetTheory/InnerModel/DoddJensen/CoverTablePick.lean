import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTableColor

/-! # 由行真值集把全域选择变成部分选择

实际真值集属于源壳，因而可取其常值代表。以指标自身和该常值的
隶属关系作守卫；不要求原层能定义一个 Σ₁ 查询的否定。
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

/-- 针对不变的两处下标，量词每进一层就同时移位。 -/
theoremₛ dj_color_if_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (a b : Fin n) :
    ∃ ψ : Formula 1 n, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧ ∀ ρ : Env N n,
      Formula.satisfies ρ ψ ↔ (M.mem (ρ.bound a).val (ρ.bound b).val → Formula.satisfies ρ φ) := by
  induction hp with
  | @bounded n p d =>
    exact ⟨.imp (pr_mem_m (.bound a) (.bound b)) p,.bounded (.imp (.member ..) d),
      ⟨pr_mem_closed_l _ _ rfl rfl,cp⟩,fun ρ =>
        (Formula.satisfies_imp_iff ..).trans (imp_congr (pr_mem_sat_l I k src ρ _ _) Iff.rfl)⟩
  | existsE hp ih =>
    obtain ⟨ψ,p,c,law⟩ := ih cp a.succ b.succ
    refine ⟨.existsE ψ,.existsE p,c,fun ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x,sat⟩ hit
      exact ⟨x,(law (ρ.push x)).mp sat hit⟩
    · intro pre
      by_cases h : M.mem (ρ.bound a).val (ρ.bound b).val
      · obtain ⟨x,sat⟩ := pre h
        exact ⟨x,(law _).mpr (fun _ => sat)⟩
      · exact ⟨Classical.choice N.nonempty,(law _).mpr (fun h' => False.elim (h h'))⟩

include real in
theoremₛ Dj_real_d.env_l {n} (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G)
    {i} (ik : M.mem i κ) :
    ∃ ρ : Env N n, ∀ r, Rd_entry_d i (ρ.bound r).val (h r) := by
  obtain_dep ⟨y,e⟩ := dj_point_coords_l (fun r => real.functions _ (hg r)) ik
  exact ⟨⟨fun r => ⟨y r,((real.functions _ (hg r)).bound_l (e r)).2⟩,
    fun _ => Classical.choice N.nonempty⟩,e⟩

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc sub sk ug uid main

theoremₛ Dj_real_d.partial_pick_l {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ)
    (cp : φ.FreeClosed) (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∀ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) → Formula.satisfies ρ (.existsE φ) →
      ∃ y : N.Domain, Rd_entry_d i y.val g ∧ Formula.satisfies (ρ.push y) φ := by
  obtain_dep ⟨J,jl,_,test⟩ := trc h hg (.existsE hp) cp
  have jx := sub J jl
  obtain_dep ⟨v,_,jv⟩ := (real.principal_inj_l Z main).1.2.2 J jx
  obtain_dep ⟨w,wg,con,_⟩ := ((main.2 _ _).mp jv).2
  let f : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let t i := Term.bound (f i)
  obtain ⟨ψ,p,c,law⟩ := dj_color_if_l Z (src := src) (hp.bind_l t)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed t (fun _ => rfl) φ).mpr cp) 1 2
  let a (ρ : Env N n) i (ik : M.mem i κ) := (ρ.push ⟨J,jx⟩).push ⟨i,sk _ ik⟩
  have read (ρ : Env N n) i (ik : M.mem i κ) z :
      Formula.satisfies ((a ρ i ik).push z) ψ ↔
        (M.mem i J → Formula.satisfies (ρ.push z) φ) :=
    (law _).trans (imp_congr Iff.rfl ((Formula.satisfies_rename _ f φ).trans
      (Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl))))))
  obtain_dep ⟨g,gg,sel⟩ := pick (Fin.cases u (Fin.cases w h)) (Fin.cases ug (Fin.cases wg hg))
    p c (by
      intro i ik
      obtain ⟨ρ,e⟩ := real.env_l Z (src := src) h hg ik
      refine ⟨a ρ i ik,Fin.cases (uid i ik) (Fin.cases (con i ik) e),?_⟩
      by_cases hit : M.mem i J
      · obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp ((test i ik ρ e).mp hit)
        exact ⟨x,(read ρ i ik _).mpr (fun _ => hx)⟩
      · exact ⟨Classical.choice N.nonempty,(read ρ i ik _).mpr (fun h' => False.elim (hit h'))⟩)
  refine ⟨g,gg,fun i ik ρ e yes => ?_⟩
  obtain ⟨σ,is,sat⟩ := sel i ik
  refine ⟨σ.bound 0,is 0,(read ρ i ik _).mp ((Formula.closed_env_l _ c ?_).mp sat)
    ((test i ik ρ e).mpr yes)⟩
  exact funext (Fin.cases rfl (Fin.cases
    (Subtype.ext ((fn0_function_l k (real.functions _ ug)).1.2 i _ _ (is 1) (uid i ik)))
    (Fin.cases (Subtype.ext ((fn0_function_l k (real.functions _ wg)).1.2 i _ _ (is 2) (con i ik)))
      (fun r => Subtype.ext ((fn0_function_l k (real.functions _ (hg r))).1.2
        i _ _ (is r.succ.succ.succ) (e r))))))

end YesMetaZFC.SetTheory.InnerModel
