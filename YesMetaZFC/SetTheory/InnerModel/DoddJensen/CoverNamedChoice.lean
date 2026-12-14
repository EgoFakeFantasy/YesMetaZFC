import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedRaw

/-! # 读名长超幂的有界选择

把“若有一个有界证人，则给出该证人”整体作为高层有界式搬运。
未触发守卫的行仍有合法的值。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {ω κ A α X c P S C d Q R D F G U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  {low : Spred_d I c X P S} {high : Spred_d I d C Q R} (am : Ra_closed_d P X)
  (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) (kx : M.mem κ X)
  (ax : M.mem A X) (cc : Dj_core_d k ω C)
  (f : Dj_names_d k ω low high D F) (pool : Dj_sigma_pool_d k ω κ c X G)
  (stock : Dj_named_pool_d k ω κ D F C G U)
local_alias "N" => smdl_structure_l I (R := S) low.1.2.1
local_alias "H" => smdl_structure_l I (R := R) high.1.2.1
local_alias "B" => {v // M.mem v X}
local_alias "W" => {v // M.mem v C}
variable {η L ρ : M.Domain} (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X ρ)
  (kp : M.mem κ ρ) (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L)
  (lim : M.IsLimitOrdinal κ)

include hw oa lx am f pool stock ke le ll inc proj kp old

/-- 在任何给定的高层查询处，原壳含其在所有内部坐标上的精确真值。 -/
theoremₛ Dj_named_pool_d.truth_l {n} (h : Fin n → M.Domain)
    (hu : ∀ i, M.mem (h i) U) {V : (Fin n → W) → Prop} (p : Dj_query_d H V) :
    ∃ J, M.mem J L ∧ M.MemberSubset J κ ∧ ∀ i, M.mem i κ → ∀ w : Fin n → W,
      (∀ r, Rd_entry_d i (w r).val (h r)) → (M.mem i J ↔ V w) := by
  obtain ⟨T,q,read⟩ := stock.evaluate_l Z hw oa lx am f pool h hu (fun _ => (0 : Fin 1)) p
  obtain ⟨a,φ,ξ,d₀,c₀,run⟩ := q.unary_l
  obtain_dep ⟨J,jl,jk,ev⟩ := proj.amen_formula_l Z lx low hw kp old d₀ c₀ ξ
  have sub := ja_value_trans_l K lx _ (inc κ (ja_value_ordinals_l K le.1 ll κ ke))
  refine ⟨J,jl,jk,fun i ik w iw => ?_⟩
  let z : B := ⟨i,sub _ ik⟩
  exact (ev z ik).trans ((run z).trans (read (fun _ => z) (fun _ => ik) w iw))

include cx cp kx ax cc

/-- 高层直接得到原 `Dj_choice_d`，而不借用外部选择替代模型中的代表。 -/
theoremₛ Dj_named_pool_d.choice_l {A' β} (ly : Ja_value_d A' β C) :
    Dj_choice_d κ L U := by
  have fn {h} (hu : M.mem h U) := ((stock h).mp hu).1
  refine ⟨?_,?_⟩
  · intro n h hu φ hφ cφ
    obtain_dep ⟨J,jl,jk,ev⟩ := stock.truth_l Z hw oa lx am f pool ke le ll inc proj kp old
      h hu (dj_amen_pure_l Z ly high hφ cφ)
    refine ⟨J,jl,fun i => ⟨fun ij => ⟨jk i ij,?_⟩,?_⟩⟩
    · obtain_dep ⟨y,iy⟩ := dj_point_coords_l (fun r => fn (hu r)) (jk i ij)
      let w : Fin n → W := fun r => ⟨y r,((fn (hu r)).bound_l (iy r)).2⟩
      exact ⟨y,iy,(Formula.closed_env_l _ cφ (ρ := ⟨y,fun _ => Classical.choice M.nonempty⟩)
        (η := ⟨y,fun _ => i⟩) rfl).mp ((ev i (jk i ij) w iy).mp ij)⟩
    · rintro ⟨ik,y,iy,sat⟩
      let w : Fin n → W := fun r => ⟨y r,((fn (hu r)).bound_l (iy r)).2⟩
      exact (ev i ik w iy).mpr ((Formula.closed_env_l _ cφ
        (ρ := ⟨y,fun _ => i⟩) (η := ⟨y,fun _ => Classical.choice M.nonempty⟩) rfl).mp sat)
  · intro n h hu t ht φ d₀ c₀
    let ψ := Formula.existsMem t φ
    let χ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
    let θ : Formula 1 (n+1) := .imp ψ.weaken χ
    have dψ : ψ.IsDelta0 := .existsMem t d₀
    have cψ : ψ.FreeClosed := (Formula.existsMem_freeClosed t φ).mpr ⟨ht,c₀⟩
    have cχ : χ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,c₀⟩
    have dθ : θ.IsDelta0 := .imp (dψ.bind_l (fun i => .bound i.succ)) (.conj (.mem ..) d₀)
    have cθ : θ.FreeClosed := ⟨(Definitional.Formula.freeClosed_weaken _).mpr cψ,cχ⟩
    let val (y : Fin n → W) : Env M n := ⟨fun j => (y j).val,fun _ => Classical.choice M.nonempty⟩
    have law (y : Fin n → W) (z : W) :
        Formula.satisfies ((val y).push z.val) θ ↔
          (Formula.satisfies (val y) ψ → Formula.satisfies ((val y).push z.val) χ) := by
      simp only [θ,Formula.satisfies_imp_iff,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    have tr := ja_value_trans_l K ly
    have same (y : Fin n → W) (z : W) :
        (fun j => (Fin.cases (motive := fun _ => W) z y j).val) =
          ((val y).push z.val).bound := funext (Fin.cases rfl (fun _ => rfl))
    obtain_dep ⟨g,gu,pick⟩ := stock.select_l Z hw oa lx am cx cp kx ax cc f pool h hu
      (dj_amen_pure_l Z ly high dθ cθ) (by
        intro i ik y _
        have yes : ∃ z : W, Formula.satisfies ((val y).push z.val) θ := by
          by_cases trial : Formula.satisfies (val y) ψ
          · obtain_dep ⟨z,zu,ok⟩ := (Formula.satisfies_existsMem_iff ..).mp trial
            have tc : M.mem (t.eval (val y)) C := by
              cases t with
              | bound j => exact (y j).property
              | free j => cases ht
            let w : W := ⟨z,tr _ tc _ zu⟩
            refine ⟨w,(law y w).mpr (fun _ => ?_)⟩
            simp only [χ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
              Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
            exact ⟨zu,ok⟩
          · let z : W := Classical.choice H.nonempty
            exact ⟨z,(law y z).mpr (fun a => False.elim (trial a))⟩
        obtain ⟨z,yes⟩ := yes
        exact ⟨z,(Formula.closed_env_l _ cθ (same y z)).mpr yes⟩)
    refine ⟨g,gu,fun i ik yes => ?_⟩
    obtain_dep ⟨u,iu,sat⟩ := yes
    obtain_dep ⟨w,wc,iw⟩ := (fn gu).2.1 i ik
    let y : Fin n → W := fun r => ⟨u r,((fn (hu r)).bound_l (iu r)).2⟩
    let z : W := ⟨w,wc⟩
    let b : Fin (n+1) → W := Fin.cases z y
    have test := pick i ik b (Fin.cases iw iu)
    have hi := (Formula.closed_env_l _ cθ (η := (val y).push z.val) (same y z)).mp test
    have ok := (law y z).mp hi ((Formula.closed_env_l _ cψ (ρ := ⟨u,fun _ => i⟩) (η := val y) rfl).mp sat)
    exact ⟨Fin.cases w u,Fin.cases iw iu,(Formula.closed_env_l _ cχ (ρ := (val y).push z.val) (η := ⟨Fin.cases w u,fun _ => i⟩) (funext (Fin.cases rfl (fun _ => rfl)))).mp ok⟩

end YesMetaZFC.SetTheory.InnerModel
