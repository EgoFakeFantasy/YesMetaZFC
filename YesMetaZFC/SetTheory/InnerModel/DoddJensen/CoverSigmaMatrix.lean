import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaFloor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 首投影以下的方块截面

任意 Σ₁ 矩阵在 κ² 上的截面都由同一个 Jη[R] 中的真实关系给出。
先在早期层取方块的单射，降回序数值域查询，再在该层内沿单射取逆像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ η a R X Y L c E : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L a X Y) (src : Spred_d I c X R E)
  (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
include hw ke wk le rel gap src no

/-- 矩阵的参数可取自整个前驱层 X，只有输出须落入早期层 L。 -/
theoremₛ Ra_first_gap_d.sigma_matrix_l (ll : Ja_value_d R η L) (lim : M.IsLimitOrdinal κ)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n) :
    ∃ D, M.mem D L ∧ M.IsSetRelationOn I D κ ∧
      ∀ x y : {v // M.mem v X}, M.mem x.val κ → M.mem y.val κ →
        (Rd_entry_d x.val y.val D ↔ Formula.satisfies ((ξ.push x).push y) φ) := by
  have tr := ja_value_trans_l K gap.level
  have lx := ja_value_mono_l K gap.above ll gap.level
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  obtain_dep ⟨Q,f,ql,fl,sq,inj⟩ := ja_square_into_l Z hw le.1 ll lim kl
  let N := smdl_structure_l I (R := E) src.1.2.1
  let ρ := ξ.push ⟨f,lx _ fl⟩
  let guardX : Formula 1 (n+5) := .conj (kpair0_m .newest (.bound 2) (.bound 1))
    (rd_entry0_m .newest (.bound 3) (.bound 4))
  have dg : guardX.IsDelta0 := .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)
  have cg : guardX.FreeClosed := ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  let arg : Fin (n+2) → Term (n+5) := Fin.cases (.bound 1) (Fin.cases (.bound 2)
    (fun i => .bound i.succ.succ.succ.succ.succ))
  have closed : ∀ i, (arg i).freeSupport = [] := by
    intro i; cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guardX cg) (hp.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg closed φ).mpr cp)
  have turn (z x y w : N.Domain) : Formula.satisfies ((((ρ.push z).push x).push y).push w) ψ ↔
      (KPair_d M w.val x.val y.val ∧ Rd_entry_d w.val z.val f) ∧
        Formula.satisfies ((ξ.push x).push y) φ := by
    rw [read,pr_base_sat_l I k src tr _ _ dg]
    apply and_congr
    · simp only [guardX, Formula.satisfies_conj_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1, pr_eval_l]
      rfl
    · refine (Formula.satisfies_bind_closed_l ⟨φ,cp⟩ _ .newest arg).trans (Formula.closed_env_l φ cp ?_)
      exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  obtain_dep ⟨B,bl,_,image⟩ := gap.sigma_formula_l Z hw ke wk le rel src no ke
    (.existsE <| .existsE <| .existsE hψ) cψ ρ
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ζ : Env M 2 := ⟨Fin.cases B (fun _ => f), fun _ => f⟩
  have cut w : χ.toUnarySchema.denote ζ w ↔ ∃ z, M.mem z B ∧ Rd_entry_d w z f := by
    simp only [χ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨D,dl,dd⟩ := ja_separation_l Z le.1 ll ql χ ζ (Fin.cases bl (fun _ => fl))
  have spec w : M.mem w D ↔ M.mem w Q ∧ ∃ z, M.mem z B ∧ Rd_entry_d w z f :=
    (dd w).trans (and_congr_right fun _ => cut w)
  have low w (wd : M.mem w D) := (sq w).mp ((spec w).mp wd).1
  refine ⟨D,dl,⟨?_,?_⟩,?_⟩
  · intro w wd
    obtain_dep ⟨x,_,y,_,p⟩ := low w wd
    exact ⟨x,y,p⟩
  · rintro x y ⟨w,p,wd⟩
    obtain_dep ⟨x',xk,y',yk,p'⟩ := low w wd
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    exact ⟨xk,yk⟩
  · intro x y xk yk
    obtain_dep ⟨w,p⟩ := I.total x.val y.val
    have wq := (sq w).mpr ⟨x.val,xk,y.val,yk,p⟩
    obtain_dep ⟨z,zk,wz⟩ := inj.1.2.2 w wq
    let zn : N.Domain := ⟨z,tr κ (lx _ kl) _ zk⟩
    have test := image zn zk
    simp only [Formula.satisfies_exists_iff] at test
    constructor
    · rintro ⟨w',p',wd⟩
      obtain_dep ⟨_,z',zb,wz'⟩ := (spec w').mp wd
      have eq : w' = w := kpair_unique_l M Z.1 p' p
      subst w'
      have ez := inj.1.1.2 w z' z wz' wz
      obtain_dep ⟨x',y',t,ok⟩ := test.mp (show M.mem z B from ez ▸ zb)
      obtain_dep ⟨⟨tag,tz⟩,yes⟩ := (turn zn x' y' t).mp ok
      have et := inj.2 t.val w z tz wz
      have same := kpair_injective_l M (et ▸ tag) p
      exact (Subtype.ext same.1 : x' = x) ▸ (Subtype.ext same.2 : y' = y) ▸ yes
    · intro yes
      let wn : N.Domain := ⟨w,tr Q (lx _ ql) _ wq⟩
      exact ⟨w,p,(spec _).mpr ⟨wq,z,test.mpr ⟨x,y,wn,(turn zn x y wn).mpr ⟨⟨p,wz⟩,yes⟩⟩,wz⟩⟩

end YesMetaZFC.SetTheory.InnerModel
