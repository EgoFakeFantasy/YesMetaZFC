import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaValues

/-! # Σ₁ 代表的有界选择

有界式的真值迹先回到早层；随后用该迹守卫同一放大查询。
空纤维上仍有值，不需在前驱层中收集所有真见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G η L Y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

include hw oa lx pool in
private theoremₛ dj_sigma_truth_l {n : Nat} (h : Fin n → M.Domain) (hg : ∀ j, M.mem (h j) G)
    {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed) :
    ∃ (d : Nat) (ψ : Formula 1 (d+1)) (ρ : Env N d), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ x : B, M.mem x.val κ → (Formula.satisfies (ρ.push x) ψ ↔ Dj_point_d h φ x.val) := by
  let W := fun (_ : Fin 1 → B) (y : Fin n → B) =>
    Formula.satisfies (⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩ : Env M n) φ
  have pred := (dj_sigma_pure_l Z lx src hp cp).rename_l (Fin.natAdd 1)
  obtain ⟨Q,p,read⟩ := pool.values_l Z hw oa lx src h hg (fun _ => 0) (P := W) pred
  obtain ⟨d,ψ,ρ,hp',cp',run⟩ := p.unary_l
  refine ⟨d,ψ,ρ,hp',cp',fun x hx => (run x).trans ((read _ (fun _ => hx)).trans ?_)⟩
  constructor
  · rintro ⟨y,t,r⟩
    exact ⟨fun i => (y i).val,t,(Formula.closed_env_l φ cp
      (ρ := ⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩) (η := ⟨fun i => (y i).val,fun _ => x.val⟩) rfl).mp r⟩
  · rintro ⟨y,t,r⟩
    refine ⟨fun j => ⟨y j,(((pool _).mp (hg j)).1.bound_l (t j)).2⟩,t,?_⟩
    exact (Formula.closed_env_l φ cp (ρ := ⟨y,fun _ => x.val⟩) (η := ⟨y,fun _ => Classical.choice M.nonempty⟩) rfl).mp r

include lx in
private theoremₛ dj_sigma_guard_l {n : Nat} {φ : Formula 1 (n+1)}
    (hp : φ.IsDelta0) (cp : φ.FreeClosed) (D : B) :
    Dj_query_d N (n := 2+n) (fun x => M.mem (x (Fin.castAdd n (1 : Fin 2))).val D.val → Formula.satisfies
      ((⟨fun i => (x (Fin.natAdd 2 i)).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push
        (x (Fin.castAdd n (0 : Fin 2))).val) φ) := by
  let ψ : Formula 1 (n+3) := .imp (.mem (.bound 0) (.bound 1)) φ.weaken.weaken
  have dc : ψ.IsDelta0 := .imp (.mem ..) ((hp.bind_l (fun i => .bound i.succ)).bind_l (fun i => .bound i.succ))
  have ce : ψ.FreeClosed :=
    ⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_weaken _).mpr ((Definitional.Formula.freeClosed_weaken _).mpr cp)⟩
  let σ : Fin (n+3) → Fin (2+n) ⊕ B :=
    Fin.cases (.inl (Fin.castAdd n (1 : Fin 2))) (Fin.cases (.inr D) (Fin.cases (.inl (Fin.castAdd n (0 : Fin 2))) (fun j => .inl (Fin.natAdd 2 j))))
  refine ((dj_sigma_pure_l Z lx src dc ce).arg_l σ).iff_l fun x => ?_
  simp only [ψ,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Definitional.Formula.weaken,
    Formula.satisfies_rename]
  refine imp_congr_right fun _ => Formula.closed_env_l φ cp ?_
  exact funext (Fin.cases rfl (fun _ => rfl))

variable (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L α X Y)
  (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
  (ll : Ja_value_d R η L)
include hw src pool ke wk le rel gap no ll

/-- 真值集属于较早的层，而所选的函数不要求在 X 内。 -/
theoremₛ Dj_sigma_pool_d.choice_l : Dj_choice_d κ L G := by
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  have tx := ja_value_trans_l K gap.level
  have ax := ja_value_mono_l K gap.above ll gap.level
  have sub : M.MemberSubset κ X := tx _ (ax _ kl)
  have tr {n} (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G) {φ : Formula 1 n}
      (d : φ.IsDelta0) (c : φ.FreeClosed) :
      ∃ S, M.mem S L ∧ ∀ i, M.mem i S ↔ M.mem i κ ∧ Dj_point_d h φ i := by
    obtain ⟨b,ψ,ρ,hp,cp,read⟩ := dj_sigma_truth_l Z hw gap.ordinal gap.level src pool h hg d c
    obtain_dep ⟨S,sl,sk,test⟩ := gap.sigma_formula_l Z hw ke wk le rel src no ke hp cp ρ
    have iff (i) (ik : M.mem i κ) : M.mem i S ↔ Dj_point_d h φ i :=
      (test ⟨i,sub i ik⟩ ik).trans (read _ ik)
    exact ⟨S,sl,fun i => ⟨fun hi => ⟨sk i hi,(iff i (sk i hi)).mp hi⟩,fun h => (iff i h.1).mpr h.2⟩⟩
  refine ⟨tr,?_⟩
  intro n h hg t ht φ d c
  have fn := fun j => ((pool _).mp (hg j)).1
  let ψ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have hp : ψ.IsDelta0 := .conj (.mem ..) d
  have cp : ψ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,c⟩
  obtain_dep ⟨D,dl,read⟩ := tr h hg (.existsMem t d) ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,c⟩)
  let W (x : Fin 2 → B) (y : Fin n → B) := M.mem (x 1).val D → Formula.satisfies
    ((⟨fun i => (y i).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push (x 0).val) ψ
  obtain ⟨Q,p,test⟩ := pool.values_l Z hw gap.ordinal gap.level src h hg (fun _ => 1)
    (P := W) (dj_sigma_guard_l Z gap.level src hp cp ⟨D,ax _ dl⟩)
  obtain ⟨b,θ,ρ,hp',cp',run⟩ := p.binary_l
  have all (x : B) (hx : M.mem x.val κ) : ∃ y, Formula.satisfies ((ρ.push x).push y) θ := by
    obtain_dep ⟨e,ie⟩ := dj_point_coords_l fn hx
    let y : Fin n → B := fun j => ⟨e j,((fn j).bound_l (ie j)).2⟩
    let ξ : Env M n := ⟨e,fun _ => Classical.choice M.nonempty⟩
    have yes : ∃ z : B, M.mem x.val D → Formula.satisfies (ξ.push z.val) ψ := by
      by_cases xd : M.mem x.val D
      · have v := (dj_point_env_l fn hx e ie _).mp ((read x.val).mp xd).2
        have a := (Formula.closed_env_l _ ((Formula.existsMem_freeClosed t φ).mpr ⟨ht,c⟩)
          (ρ := ⟨e,fun _ => x.val⟩) (η := ξ) rfl).mp v
        obtain_dep ⟨z,zt,ok⟩ := (Formula.satisfies_existsMem_iff ..).mp a
        have tl : M.mem (t.eval ξ) X := by
          cases t with
          | bound j => exact ((fn j).bound_l (ie j)).2
          | free j => cases ht
        refine ⟨⟨z,tx _ tl _ zt⟩,fun _ => ?_⟩
        simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
          Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
        exact ⟨zt,ok⟩
      · exact ⟨x,fun h => False.elim (xd h)⟩
    obtain_dep ⟨z,s⟩ := yes
    exact ⟨z,(run x z).mpr ((test _ (fun _ => hx)).mpr ⟨y,ie,s⟩)⟩
  obtain_dep ⟨g,gg,sel⟩ := pool.select_l Z hw gap.ordinal gap.level src sub hp' cp' ρ all
  refine ⟨g,gg,fun i ik yes => ?_⟩
  obtain_dep ⟨z,zx,iz⟩ := ((pool _).mp gg).1.2.1 i ik
  let x : B := ⟨i,sub i ik⟩
  let u : B := ⟨z,zx⟩
  obtain_dep ⟨y,iy,s⟩ := (test (Fin.cases (n := 1) (motive := fun _ => B) u (fun _ => x)) (fun _ => ik)).mp ((run x u).mp (sel x u iz))
  refine ⟨Fin.cases z (fun j => (y j).val), Fin.cases iz (fun j => iy j),?_⟩
  refine (Formula.closed_env_l ψ cp (ρ := (⟨fun j => (y j).val,fun _ => Classical.choice M.nonempty⟩ : Env M n).push z) ?_).mp (s ((read i).mpr ⟨ik,yes⟩))
  exact funext (Fin.cases rfl (fun _ => rfl))

end YesMetaZFC.SetTheory.InnerModel
