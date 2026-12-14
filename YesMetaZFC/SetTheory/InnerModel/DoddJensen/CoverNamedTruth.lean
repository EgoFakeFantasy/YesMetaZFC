import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedMap

/-! # 带谓词高层的真值传递

把带谓词的有界逐行判定与 Σ₁ 同时选取分开。前者不在定义中
要求谓词自身是域内元素，故也能用于归约出来的主码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {c X R E d T S V : M.Domain}

def Dj_table_match_d (k : M.Models KP)
    (src : Spred_d (kp_pair_l k) c X R E) (dst : Spred_d (kp_pair_l k) d T S V)
    (κ δ G F : M.Domain) : Prop :=
  let N := smdl_structure_l (kp_pair_l k) (R := E) src.1.2.1
  let P := smdl_structure_l (kp_pair_l k) (R := V) dst.1.2.1
  ∀ {n} {φ : Formula 1 n}, Pr_delta_d φ → φ.FreeClosed →
    ∀ {ξ}, M.mem ξ δ → ∀ h : Fin n → M.Domain, (∀ r, M.mem (h r) G) →
    ∀ η : Env P n, (∀ r, Dj_realize_d F (h r) ξ (η.bound r).val) →
    ∃ i, M.mem i κ ∧ ∀ ρ : Env N n, (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

def Dj_table_push_d (k : M.Models KP)
    (src : Spred_d (kp_pair_l k) c X R E) (dst : Spred_d (kp_pair_l k) d T S V)
    (m : M.Domain) : Prop :=
  let N := smdl_structure_l (kp_pair_l k) (R := E) src.1.2.1
  let P := smdl_structure_l (kp_pair_l k) (R := V) dst.1.2.1
  ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
    ∀ (ρ : Env N n) (η : Env P n), (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m) →
      (∀ x, Formula.satisfies (ρ.push x) φ) → ∀ y, Formula.satisfies (η.push y) φ

end YesMetaZFC.SetTheory.InnerModel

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
  (main : Dj_principal_d κ δ X G T F m)
  (pick : Dj_table_uniform_d k src κ G) (rows : Dj_table_match_d k src dst κ δ G F)

include real rows

include pick in
/-- 对任意实际种子传递逐行成立的 Σ₁ 公式。 -/
theoremₛ Dj_table_match_d.total_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    {ξ} (xd : M.mem ξ δ) (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    (η : Env P n) (rep : ∀ r, Dj_realize_d F (h r) ξ (η.bound r).val)
    (all : ∀ i, M.mem i κ → ∃ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ Formula.satisfies ρ φ) :
    Formula.satisfies η φ := by
  induction hp with
  | bounded d =>
    obtain_dep ⟨i,ik,read⟩ := rows d cp xd h hg η rep
    obtain ⟨ρ,values,sat⟩ := all i ik
    exact (read ρ values).mp sat
  | existsE hp ih =>
    obtain_dep ⟨g,gg,wit⟩ := pick h hg hp cp (fun i ik => by
      obtain ⟨ρ,values,sat⟩ := all i ik
      exact ⟨ρ,values,(Formula.satisfies_exists_iff ..).mp sat⟩)
    obtain_dep ⟨u,ut,gu⟩ := real.value_l Z ⟨g,ξ,gg,xd⟩
    exact (Formula.satisfies_exists_iff ..).mpr
      ⟨⟨u,ut⟩,ih cp (Fin.cases g h) (Fin.cases gg hg) (η.push ⟨u,ut⟩)
        (Fin.cases gu rep) wit⟩

include main

private theoremₛ dj_table_reflect_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (η : Env P n) (yes : Formula.satisfies η φ) :
    ∃ ρ : Env N n, (∀ r x, Rd_entry_d x (η.bound r).val m → (ρ.bound r).val = x) ∧
      Formula.satisfies ρ φ := by
  induction hp with
  | bounded d =>
    obtain_dep ⟨ξ,xd,f,fg,rep,cs⟩ := real.common_constant_l Z main dst η
    obtain_dep ⟨i,ik,read⟩ := rows d cp xd f fg η rep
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

theoremₛ Dj_table_match_d.elementary_l : Spred_s1map_d I c E d V m src.1 dst.1 := by
  have h0 : Spred_s0map_d I c E d V m src.1 dst.1 := by
    refine ⟨real.principal_inj_l Z main,?_⟩
    intro n φ cp hp ρ η par
    obtain_dep ⟨ξ,xd,h,hg,rep,cs⟩ := real.common_constant_l Z main dst η
    obtain_dep ⟨i,ik,read⟩ := rows hp cp xd h hg η rep
    exact read ρ (fun r => cs _ _ (par r) _ ik)
  refine ⟨h0.inject,?_⟩
  intro n φ cp hp ρ η par
  refine ⟨h0.sigma1_forward_l I hp cp ρ η par,fun h => ?_⟩
  obtain ⟨σ,same,ok⟩ := dj_table_reflect_l Z (src := src) (dst := dst) real main rows hp cp η h
  exact (Formula.closed_env_l φ cp (ρ := σ) (η := ρ) (funext fun i => Subtype.ext (same i _ (par i)))).mp ok

include pick in
theoremₛ Dj_table_match_d.push_l : Dj_table_push_d k src dst m := by
  intro n φ hp cp ρ η par all y
  obtain_dep ⟨x,rep⟩ := real.onto_l Z y.property
  have ex i : ∃ f, M.mem f G ∧ Rs_const_d κ (ρ.bound i).val f :=
    ((main.2 _ _).mp (par i)).2.imp fun _ h => ⟨h.1,h.2.1⟩
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice ex
  refine rows.total_l Z real pick hp cp x.index
    (Fin.cases x.fn f) (Fin.cases x.member (fun i => (hf i).1)) (η.push y)
    (Fin.cases rep (fun i => real.const_at_l Z main x.index (hf i).1 (hf i).2 (par i))) ?_
  intro i ik
  obtain_dep ⟨a,ax,ia⟩ := (real.functions _ x.member).2.1 i ik
  exact ⟨ρ.push ⟨a,ax⟩,Fin.cases ia (fun r => (hf r).2 i ik),all _⟩

end YesMetaZFC.SetTheory.InnerModel
