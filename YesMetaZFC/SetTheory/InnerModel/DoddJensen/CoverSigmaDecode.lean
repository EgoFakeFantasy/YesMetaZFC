import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile

/-! # 把带谓词的有界式接入有界 Łoś 的纯成员语法

若谓词本身是层内的集合，则在首槽放该集合。量词只在原界内移动。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (k : M.Models KP)
local_alias "I" => kp_pair_l k

include k in
private theoremₛ dj_delta_read_l {n} (q : Sb_src n) :
    ∃ φ : Formula 1 (n+1), φ.IsDelta0 ∧ φ.FreeClosed ∧
      ∀ (R : M.Domain) (ρ : Env M n), Formula.satisfies (ρ.push R) φ ↔ q.read R ρ.bound := by
  induction q with
  | top => exact ⟨.truth,.truth,trivial,fun _ _ => Iff.rfl⟩
  | eq i j =>
    exact ⟨Formula.extensionalEq (.bound i.succ) (.bound j.succ),.atom ..,
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
      fun _ _ => Formula.satisfies_extensionalEq_iff_eq k.1 ..⟩
  | mem i j => exact ⟨.mem (.bound i.succ) (.bound j.succ),.mem ..,⟨rfl,rfl⟩,fun _ _ => Iff.rfl⟩
  | pred i => exact ⟨.mem (.bound i.succ) .newest,.mem ..,⟨rfl,rfl⟩,fun _ _ => Iff.rfl⟩
  | neg p ih =>
    obtain ⟨φ,d,c,read⟩ := ih
    exact ⟨.neg φ,.neg d,c,fun R ρ => (Formula.satisfies_neg_iff ..).trans (not_congr (read R ρ))⟩
  | nor p q ih jh =>
    obtain ⟨φ,d,c,read⟩ := ih
    obtain ⟨ψ,e,b,test⟩ := jh
    exact ⟨.neg (.disj φ ψ),.neg (.disj d e),⟨c,b⟩,
      fun R ρ => (Formula.satisfies_neg_iff ..).trans
        (not_congr ((Formula.satisfies_disj_iff ..).trans (or_congr (read R ρ) (test R ρ))))⟩
  | @ex n i p ih =>
    obtain ⟨φ,d,c,read⟩ := ih
    let s : Fin (n+2) → Fin (n+2) := Fin.cases 1 (Fin.cases 0 (fun j => j.succ.succ))
    let v := fun j => Term.bound (s j)
    have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr c
    refine ⟨Formula.existsMem (.bound i.succ) (φ.bind v),.existsMem _ (d.bind_l v),
      (Formula.existsMem_freeClosed ..).mpr ⟨rfl,cv⟩,fun R ρ => ?_⟩
    rw [Formula.satisfies_existsMem_iff,Sb_src.read]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    refine (Formula.satisfies_rename _ s φ).trans ((Formula.closed_env_l φ c ?_).trans
      ((read R (ρ.push y)).trans ?_))
    · exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    · exact Iff.of_eq (congrArg (p.read R) (funext (Fin.cases rfl (fun _ => rfl))))

/-- 在源、目标上使用同一纯有界式，附加一个参数作相对谓词。 -/
theoremₛ dj_predicate_delta_l {n} {p : Formula 1 n} (hp : Pr_delta_d p) (cp : p.FreeClosed) :
    ∃ φ : Formula 1 (n+1), φ.IsDelta0 ∧ φ.FreeClosed ∧
      ∀ {c X A E : M.Domain} (sx : Spred_d I c X A E), M.TransitiveSet X →
        ∀ ρ : Env (smdl_structure_l I (R := E) sx.1.2.1) n,
          (Formula.satisfies ((pr_env_l I (hs := sx) ρ).push A) φ ↔ Formula.satisfies ρ p) := by
  obtain ⟨q,test⟩ := pr_delta_src_l I k hp cp
  obtain ⟨φ,d,c,read⟩ := dj_delta_read_l k q
  exact ⟨φ,d,c,fun sx tx ρ => (read _ _).trans (test sx tx ρ)⟩

end YesMetaZFC.SetTheory.InnerModel
