import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaCoreCut
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenMaster

/-! # 任意 K 内顺从谓词的主码仍在 K

把存在量词逐一限于指定的目标层。仅使用该层在 K 中和传递的事实，
不需要 K 或层本身判定同一非有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω T S d V A : M.Domain}

private theoremₛ dj_amen_slide_l {n} {q : Formula 1 (n+3)}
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

theoremₛ dj_amen_target_l {n} {φ : Formula 1 n} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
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
    obtain ⟨r,e,b,read⟩ := dj_amen_slide_l (M := M) d c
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
theoremₛ Dj_core_d.amen_cut_l (hw : M.IsOmega ω) (cs : Dj_core_d k ω S)
    (ct : Dj_core_d k ω T) (tx : M.TransitiveSet T) (dst : Spred_d I d T S V)
    (core : Dj_core_d k ω A)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (η : Env (smdl_structure_l I (R := V) dst.1.2.1) n) :
    ∃ D, Dj_core_d k ω D ∧ M.MemberSubset D A ∧
      ∀ y : {v // M.mem v T}, M.mem y.val D ↔ M.mem y.val A ∧ Formula.satisfies (η.push y) φ := by
  obtain ⟨q,d,c,test⟩ := dj_amen_target_l Z hp cp
  obtain ⟨r,e,a,read⟩ := dj_amen_slide_l (M := M) d c
  let χ : Delta0UnarySchema (n+2) := { code := Definitional.ClosedFormula.of_open r a, delta0 := e.of_open_l a }
  let ρ := ((pr_env_l I (hs := dst) η).push S).push T
  obtain_dep ⟨D,cd,rows⟩ := core.sep_l Z hw χ ρ (Fin.cases ct
    (Fin.cases cs (fun i => ct.transitive_l Z (η.bound i).property)))
  refine ⟨D,cd,fun y hy => ((rows y).mp hy).1,fun y => (rows y.val).trans (and_congr Iff.rfl ?_)⟩
  rw [UnarySchema.denote_iff]
  simp only [χ, Definitional.ClosedFormula.erase_of_open]
  refine (read T S (pr_env_l I (hs := dst) η) y.val).trans
    ((Formula.closed_env_l q c ?_).trans (test dst tx (η.push y)))
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

/-- 高度可以等于第一投影，此时真实序数高度不是层内参数。 -/
theoremₛ Ra_mc_d.amen_core_l {R a ρ p Q}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lt : Ja_value_d R a T)
    (ct : Dj_core_d k ω T) (cs : Dj_core_d k ω S)
    (dst : Spred_d I d T S V) (amen : Ra_closed_d S T)
    (op : M.IsOrdinal ρ) (sub : M.MemberSubset ρ T) (pt : M.mem p T)
    (mc : Ra_mc_d k ω d T ρ p Q) :
    Dj_core_d k ω Q := by
  let N := smdl_structure_l I (R := V) dst.1.2.1
  let u : N.Domain := ⟨p,pt⟩
  have tr := ja_value_trans_l K lt
  have height : M.mem ρ T ∨ Ra_height_d ρ T := by
    by_cases h : M.mem ρ T
    · exact Or.inl h
    refine Or.inr fun y => ⟨fun hy => ⟨sub y hy,op.mem hy⟩,?_⟩
    rintro ⟨yt,oy⟩
    rcases KP.ordinal_trichotomy_l k oy op with eq | yp | py
    · exact (h (eq ▸ yt)).elim
    · exact yp
    · exact (h (tr y yt ρ py)).elim
  have qt : M.MemberSubset Q T := by
    intro q hq
    obtain_dep ⟨x,t,j,s,tag,key,xr,⟨b,bw,fs⟩,z,i,a,n,F,r,iw,idx,num,ha,_⟩ := (mc q).mp hq
    have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    have xb := sub x xr
    have cl := (ja_value_closed_l K oa lt).1
    obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
    have jb := ja_natural_mem_l Z lt xb ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
    have sb := rd_finite_seq_mem_l Z hw cl xb bw (fs.mono_target_l I sub)
    balance [cl .opair, rd_opair_value_l, Z.1, cl]
  have prove {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
      (ξ : Env N n) (read : ∀ x : N.Domain, Formula.satisfies (ξ.push x) φ ↔ M.mem x.val Q) :
      Dj_core_d k ω Q := by
    obtain_dep ⟨D,cd,dt,law⟩ := cs.amen_cut_l Z hw ct tr dst ct hp cp ξ
    have eq := Z.1.eq_of_same_members D Q fun x => by
      by_cases xt : M.mem x T
      · exact (law ⟨x,xt⟩).trans ((and_iff_right xt).trans (read ⟨x,xt⟩))
      exact iff_of_false (fun h => xt (dt x h)) (fun h => xt (qt x h))
    exact eq ▸ cd
  rcases height with ht | ht
  · obtain_dep ⟨φ,hφ,cφ,read⟩ := mc.amen_definable_l Z hw oa lt dst amen ht pt
    let ξ : Env N 2 := ⟨fun j => [⟨ρ,ht⟩,u].get j,fun _ => u⟩
    refine prove hφ cφ ξ fun x => Iff.trans ?_ (read x)
    apply Formula.closed_env_l _ cφ
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  · obtain_dep ⟨φ,hφ,cφ,read⟩ := mc.amen_height_l Z hw oa lt dst amen ht pt
    let ξ : Env N 1 := ⟨fun _ => u,fun _ => u⟩
    refine prove hφ cφ ξ fun x => Iff.trans ?_ (read x)
    apply Formula.closed_env_l _ cφ
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))

end YesMetaZFC.SetTheory.InnerModel
