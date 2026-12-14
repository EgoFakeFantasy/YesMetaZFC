import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution

/-! # 长超幂代表共用一个内部 Σ₁ 程序

程序的缺省值是输入，查询槽是输出。除输入以外的参数只装入一次，
因而同一程序可在原模型内同时运行于整个临界序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω R α X c E : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 将外层的双参数查询编成一份码，整个环境可保持不变。 -/
theoremₛ dj_sigma_program_l (hw : M.IsOmega ω)
    (src : Spred_d I c X R E) (tr : M.TransitiveSet X)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n) :
    ∃ a l F r i b s, Ss1_formula_d I ω a l F r ∧ M.mem i ω ∧ M.mem b ω ∧
      M.IsSetFunctionFromTo I s b X ∧ ∀ x y : {v // M.mem v X},
        Ssk_wit_d I ω c X x.val a i s y.val ↔ Formula.satisfies ((ξ.push x).push y) φ := by
  let N := smdl_structure_l I (R := E) src.1.2.1
  let slot : Fin (n+2) → Fin (n+2) := Fin.cases 0 (Fin.cases (Fin.last n).succ (fun i => i.castSucc.succ))
  let arg : Fin (n+2) → Term (n+2) := fun i => .bound (slot i)
  have closed := (Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cp
  obtain_dep ⟨a,l,F,r,v,form,num,compile⟩ := pr_s1_code_l I Z hw (hp.bind_l arg) closed
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  let t (i : Fin (n+1)) := ((ξ.push ⟨u,ux⟩).bound i).val
  obtain_dep ⟨b,s,nb,fs,read⟩ := ra_s1_assign_l Z hw (fun j : Fin (n+1) => v j.castSucc) t
    (fun j => num j.castSucc) (fun j => ((ξ.push ⟨u,ux⟩).bound j).property)
  refine ⟨a,l,F,r,v 0,b,s,form,num_mem_l Z.1 hw (num 0),num_mem_l Z.1 hw nb,fs,fun x y => ?_⟩
  let ρ : Env N (n+1) := ⟨Fin.lastCases x ξ.bound,ξ.free⟩
  have vals (j : Fin n) : Rd_entry_d (v j.succ.castSucc) (ρ.bound j.castSucc).val s := by
    have hj : ρ.bound j.castSucc = ξ.bound j := @Fin.lastCases_castSucc n (fun _ => N.Domain) x ξ.bound j
    rw [hj]
    exact read j.succ
  have last : (ρ.bound (Fin.last n)).val = x.val := congrArg Subtype.val (show ρ.bound (Fin.last n) = x from @Fin.lastCases_last n (fun _ => N.Domain) x ξ.bound)
  refine (compile.default_read_l Z hw src tr x.property form.1 num nb fs ρ vals last y).trans ?_
  refine (Formula.satisfies_bind_closed_l ⟨φ,cp⟩ _ .newest arg).trans (Formula.closed_env_l φ cp ?_)
  refine funext (Fin.cases rfl (Fin.cases ?_ (fun i => ?_)))
  · exact @Fin.lastCases_last n (fun _ => N.Domain) x ξ.bound
  · exact @Fin.lastCases_castSucc n (fun _ => N.Domain) x ξ.bound i

/-- 对任意内部合法码及固定赋值，统一得到同一层内的程序参数。 -/
theoremₛ dj_sigma_slots_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) {u a l F r i b s} (ux : M.mem u X)
    (ha : Ss1_formula_d I ω a l F r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fs : M.IsSetFunctionFromTo I s b X) :
    M.mem a X ∧ M.mem i X ∧ M.mem s X := by
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  exact ⟨ja_sformula_mem_l Z hw oa lx ux ha.1,
    ja_natural_mem_l Z lx ux ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw)),
    rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa lx).1 ux bw fs⟩

/-- 同一参数列把任意二元程序的非空纤维一致选成单元。
这里不要求程序在所有输入上有值。 -/
theoremₛ dj_sigma_uniform_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E)
    {n : Nat} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := E) src.1.2.1) n) :
    ∃ ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 3, ∀ x : {v // M.mem v X},
      (∀ y, Formula.satisfies ((ρ.push x).push y) pr_skw_m →
        Formula.satisfies ((ξ.push x).push y) φ) ∧
      ((∃ y, Formula.satisfies ((ξ.push x).push y) φ) →
        ∃ y, Formula.satisfies ((ρ.push x).push y) pr_skw_m ∧
          ∀ z, Formula.satisfies ((ρ.push x).push z) pr_skw_m → z = y) := by
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,run⟩ := dj_sigma_program_l Z hw src
    (ja_value_trans_l K lx) hp cp ξ
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  let ρ : Env (smdl_structure_l I (R := E) src.1.2.1) 3 :=
    ⟨fun j => [⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j,fun _ => ⟨u,ux⟩⟩
  refine ⟨ρ,fun x => ?_⟩
  have choose := ja_skw_l Z hw oa lx src (fun _ _ => Iff.rfl) (ρ.push x) ha iw
  exact ⟨fun y h => (run x y).mp (choose.1 y h), fun ⟨y,h⟩ => choose.2 ⟨y,(run x y).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
