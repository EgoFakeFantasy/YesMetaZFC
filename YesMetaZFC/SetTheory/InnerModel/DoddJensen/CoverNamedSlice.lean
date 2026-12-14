import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedLevel

/-! # 只从 Σ₁ 初等与带参 Π₂ 保持搬运切片

此处的 P 和 P' 是附加谓词。可传给任意一对满足接口的结构，
不必是原构造基，也不假定 P 在源域内或 P' 在目标域内。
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

private theoremₛ dj_table_if_l {n} {a φ : Formula 1 n} (ha : Pr_delta_d a) (ca : a.FreeClosed)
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


variable (push : Dj_table_push_d k src dst m) (ff : Spred_s1map_d I c E d V m src.1 dst.1)
include push ff

theoremₛ Dj_table_push_d.test_l {n} {a φ : Formula 1 (n+1)}
    (ha : Pr_delta_d a) (ca : a.FreeClosed) (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m)
    (all : ∀ x, Formula.satisfies (ρ.push x) a ↔ Formula.satisfies (ρ.push x) φ)
    (y : P.Domain) : Formula.satisfies (η.push y) a ↔ Formula.satisfies (η.push y) φ := by
  constructor
  · obtain ⟨ψ,d,c,read⟩ := dj_table_if_l ha ca hp cp
    exact (read _).mp (push d c ρ η par
      (fun x => (read _).mpr (all x).mp) y)
  · intro yes
    apply Classical.byContradiction
    intro bad
    obtain ⟨ψ,d,c,read⟩ := pr_s1_guard_l (.neg ha) ca hp cp
    have up := (Formula.satisfies_exists_iff η ψ).mpr
      ⟨y,(read _).mpr ⟨(Formula.satisfies_neg_iff ..).mpr bad,yes⟩⟩
    obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp
      ((ff.source (.existsE ψ) c (.existsE d) ρ η par).mpr up)
    have down := (read _).mp hx
    exact (Formula.satisfies_neg_iff ..).mp down.1 ((all x).mpr down.2)


theoremₛ Dj_table_push_d.slice_l {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m)
    {a b U W} (ab : Rd_entry_d a b m) (uw : Rd_entry_d U W m)
    (all : ∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val a ∧ Formula.satisfies (ρ.push x) φ) :
    ∀ y : P.Domain, M.mem y.val W ↔ M.mem y.val b ∧ Formula.satisfies (η.push y) φ := by
  let σ := (ρ.push ⟨a,((fn0_of_function_l k ff.inject.1).bound_l ab).1⟩).push ⟨U,((fn0_of_function_l k ff.inject.1).bound_l uw).1⟩
  let τ := (η.push ⟨b,((fn0_of_function_l k ff.inject.1).bound_l ab).2⟩).push ⟨W,((fn0_of_function_l k ff.inject.1).bound_l uw).2⟩
  let f : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let g (i) := Term.bound (f i)
  have test {D : Structure.{u}} (r : Env D n) (x y z) :
      Formula.satisfies (((r.push x).push y).push z) (φ.bind g) ↔ Formula.satisfies (r.push z) φ :=
    (Formula.satisfies_rename _ f φ).trans (Formula.closed_env_l _ cp
      (funext (Fin.cases rfl (fun _ => rfl))))
  have guard : Pr_delta_d (pr_mem_m (.newest : Term (n+3)) (.bound 2)) := .member _ _
  have check : Pr_delta_d (pr_mem_m (.newest : Term (n+3)) (.bound 1)) := .member _ _
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l guard (pr_mem_closed_l _ _ rfl rfl) (hp.bind_l g)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) φ).mpr cp)
  intro y
  have e := Dj_table_push_d.test_l Z (src := src) (dst := dst) push ff check (pr_mem_closed_l _ _ rfl rfl)
    hψ cψ σ τ (Fin.cases uw (Fin.cases ab par)) (fun x =>
      (pr_mem_sat_l I k src (σ.push x) .newest (.bound 1)).trans ((all x).trans
        ((and_congr (pr_mem_sat_l I k src (σ.push x) .newest (.bound 2)) (test ρ ⟨a,((fn0_of_function_l k ff.inject.1).bound_l ab).1⟩ ⟨U,((fn0_of_function_l k ff.inject.1).bound_l uw).1⟩ x)).symm.trans (read _).symm))) y
  exact (pr_mem_sat_l I k dst (τ.push y) .newest (.bound 1)).symm.trans (e.trans
    ((read _).trans (and_congr (pr_mem_sat_l I k dst (τ.push y) .newest (.bound 2)) (test η ⟨b,((fn0_of_function_l k ff.inject.1).bound_l ab).2⟩ ⟨W,((fn0_of_function_l k ff.inject.1).bound_l uw).2⟩ y))))

end YesMetaZFC.SetTheory.InnerModel
