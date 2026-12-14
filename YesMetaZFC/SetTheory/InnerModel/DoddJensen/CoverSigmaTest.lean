import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaLevel

/-! # 在任意目标参数处检验原层的 Σ₁ 切片

一向用 Π₂ 保持，反向把有界守卫合取进 Σ₁ 反例。不能只核对原来就有
常值代表的点。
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
/-- 把有界前提移入存在量词串。 -/
private theoremₛ dj_sigma_if_l {n} {a φ : Formula 1 n} (ha : Pr_delta_d a) (ca : a.FreeClosed)
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) :
    ∃ ψ : Formula 1 n, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ ψ ↔
        (Formula.satisfies ρ a → Formula.satisfies ρ φ) := by
  induction hf with
  | bounded h => exact ⟨.imp a _,.bounded (.imp ha h),⟨ca,cf⟩,fun _ => Formula.satisfies_imp_iff ..⟩
  | @existsE n φ h ih =>
    obtain ⟨ψ,hψ,cψ,read⟩ := ih (a := a.weaken) (ha.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken a).mpr ca) cf
    refine ⟨.existsE ψ,.existsE hψ,cψ,fun {N} ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have test x : Formula.satisfies (ρ.push x) ψ ↔
        (Formula.satisfies ρ a → Formula.satisfies (ρ.push x) φ) := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    constructor
    · rintro ⟨x,hx⟩ ok
      exact ⟨x,(test x).mp hx ok⟩
    · intro pre
      by_cases yes : Formula.satisfies ρ a
      · obtain ⟨x,hx⟩ := pre yes
        exact ⟨x,(test x).mpr (fun _ => hx)⟩
      · exact ⟨Classical.choice N.nonempty,(test _).mpr (fun h => False.elim (yes h))⟩

include hw oa lx pool sub real main choice sv

/-- 把原层统一的 Σ₁ 断言传给目标中任意一个参数，不要求它本身有常值代表。 -/
theoremₛ Dj_real_d.pred_push_l {n} {φ : Formula 1 (n+1)}
    (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (ρ : Env N n) (η : Env P n)
    (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m)
    (all : ∀ x, Formula.satisfies (ρ.push x) φ) (y : P.Domain) :
    Formula.satisfies (η.push y) φ := by
  obtain_dep ⟨x,rep⟩ := real.onto_l Z y.property
  have ex i : ∃ f, M.mem f G ∧ Rs_const_d κ (ρ.bound i).val f :=
    ((main.2 _ _).mp (par i)).2.imp fun _ h => ⟨h.1,h.2.1⟩
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice ex
  refine real.sigma_total_l Z hw oa lx src pool sub choice main sv dst hp cp x.index
    (Fin.cases x.fn f) (Fin.cases x.member (fun i => (hf i).1)) (η.push y)
    (Fin.cases rep (fun i => real.const_at_l Z main x.index (hf i).1 (hf i).2 (par i))) ?_
  intro i ik
  obtain_dep ⟨a,ax,ia⟩ := (real.functions _ x.member).2.1 i ik
  exact ⟨ρ.push ⟨a,ax⟩,Fin.cases ia (fun r => (hf r).2 i ik),all _⟩

theoremₛ Dj_real_d.pred_test_l {n} {a φ : Formula 1 (n+1)}
    (ha : Pr_delta_d a) (ca : a.FreeClosed) (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m)
    (all : ∀ x, Formula.satisfies (ρ.push x) a ↔ Formula.satisfies (ρ.push x) φ)
    (y : P.Domain) : Formula.satisfies (η.push y) a ↔ Formula.satisfies (η.push y) φ := by
  constructor
  · obtain ⟨ψ,d,c,read⟩ := dj_sigma_if_l ha ca hp cp
    exact (read _).mp (real.pred_push_l Z hw oa lx src pool sub choice main sv dst d c ρ η par
      (fun x => (read _).mpr (all x).mp) y)
  · intro yes
    apply Classical.byContradiction
    intro bad
    obtain ⟨ψ,d,c,read⟩ := pr_s1_guard_l (.neg ha) ca hp cp
    have ff := real.pred_elementary_l Z lx src choice main sv dst
    have up := (Formula.satisfies_exists_iff η ψ).mpr
      ⟨y,(read _).mpr ⟨(Formula.satisfies_neg_iff ..).mpr bad,yes⟩⟩
    obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp
      ((ff.source (.existsE ψ) c (.existsE d) ρ η par).mpr up)
    have down := (read _).mp hx
    exact (Formula.satisfies_neg_iff ..).mp down.1 ((all x).mpr down.2)

end YesMetaZFC.SetTheory.InnerModel
