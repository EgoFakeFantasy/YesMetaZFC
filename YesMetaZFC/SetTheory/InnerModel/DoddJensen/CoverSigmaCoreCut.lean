import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaCut

/-! # 目标层 Σ₁ 真值在 K 内的截面

把存在量词逐一限于指定的目标层。仅使用该层在 K 中和传递的事实，
不需要 K 或层本身判定同一非有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω T S d V A : M.Domain}

private theoremₛ dj_sigma_slide_l {n} {q : Formula 1 (n+3)}
    (d : q.IsDelta0) (c : q.FreeClosed) :
    ∃ φ : Formula 1 (n+3), φ.IsDelta0 ∧ φ.FreeClosed ∧
      ∀ (T S : M.Domain) (ρ : Env M n) x, Formula.satisfies (((ρ.push S).push T).push x) φ ↔
        Formula.satisfies (((ρ.push x).push S).push T) q := by
  let s : Fin (n+3) → Fin (n+3) :=
    Fin.cases 1 (Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ)))
  let g := fun i => Term.bound (s i)
  exact ⟨q.bind g,d.bind_l g,
    (Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) q).mpr c,
    fun T S ρ x => (Formula.satisfies_rename _ s q).trans (Formula.closed_env_l q c
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ dj_sigma_target_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ q : Formula 1 (n+2), q.IsDelta0 ∧ q.FreeClosed ∧
      ∀ {d T S V : M.Domain} (sx : Spred_d I d T S V), M.TransitiveSet T →
        ∀ ρ : Env (smdl_structure_l I (R := V) sx.1.2.1) n,
          Formula.satisfies (((pr_env_l I (hs := sx) ρ).push S).push T) q ↔
            Formula.satisfies ρ φ := by
  induction hp with
  | bounded h =>
    obtain ⟨q,d,c,read⟩ := dj_predicate_delta_l k h cp
    refine ⟨q.weaken,d.bind_l (fun i => .bound i.succ),
      (Definitional.Formula.freeClosed_weaken q).mpr c,fun sx tr ρ => ?_⟩
    rw [Definitional.Formula.weaken, Formula.satisfies_rename]
    exact read sx tr ρ
  | @existsE n p h ih =>
    obtain ⟨q,d,c,test⟩ := ih cp
    obtain ⟨r,e,b,read⟩ := dj_sigma_slide_l (M := M) d c
    refine ⟨.existsMem .newest r,.existsMem _ e,
      (Formula.existsMem_freeClosed ..).mpr ⟨rfl,b⟩,fun {d T S V} sx tr ρ => ?_⟩
    rw [Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff]
    have turn (z : {v // M.mem v T}) :
        Formula.satisfies ((((pr_env_l I (hs := sx) ρ).push S).push T).push z.val) r ↔
          Formula.satisfies (ρ.push z) p := by
      refine (read T S _ z.val).trans ((Formula.closed_env_l q c ?_).trans
        (test sx tr (ρ.push z)))
      exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
    constructor
    · rintro ⟨z,zt,hz⟩
      exact ⟨⟨z,zt⟩,(turn ⟨z,zt⟩).mp hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z.val,z.property,(turn z).mpr hz⟩

/-- 整个目标切片属于 K，而不仅是在 M 中有界。 -/
theoremₛ Dj_core_d.sigma_cut_l (hw : M.IsOmega ω) (cs : Dj_core_d k ω S)
    (level : Ra_level_d S T) (dst : Spred_d I d T S V)
    (core : Dj_core_d k ω A)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (η : Env (smdl_structure_l I (R := V) dst.1.2.1) n) :
    ∃ D, Dj_core_d k ω D ∧ M.MemberSubset D A ∧
      ∀ y : {v // M.mem v T}, M.mem y.val D ↔ M.mem y.val A ∧ Formula.satisfies (η.push y) φ := by
  obtain_dep ⟨b,ob,lt⟩ := level
  have ct := cs.jensen_l Z hw ob lt
  obtain ⟨q,d,c,test⟩ := dj_sigma_target_l Z hp cp
  obtain ⟨r,e,a,read⟩ := dj_sigma_slide_l (M := M) d c
  let χ : Delta0UnarySchema (n+2) := { code := Definitional.ClosedFormula.of_open r a, delta0 := e.of_open_l a }
  let ρ := ((pr_env_l I (hs := dst) η).push S).push T
  obtain_dep ⟨D,cd,rows⟩ := core.sep_l Z hw χ ρ (Fin.cases ct
    (Fin.cases cs (fun i => ct.transitive_l Z (η.bound i).property)))
  refine ⟨D,cd,fun y hy => ((rows y).mp hy).1,fun y => (rows y.val).trans (and_congr Iff.rfl ?_)⟩
  rw [UnarySchema.denote_iff]
  simp only [χ, Definitional.ClosedFormula.erase_of_open]
  refine (read T S (pr_env_l I (hs := dst) η) y.val).trans
    ((Formula.closed_env_l q c ?_).trans (test dst (ja_value_trans_l K lt) (η.push y)))
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

end YesMetaZFC.SetTheory.InnerModel
