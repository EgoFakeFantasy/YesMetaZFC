import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameIndexCombine

/-! # 二元查询的内部程序

默认参数作为坐标 1，输出槽作为坐标 0。下式以模型中的程序号与参数列
量化，不把固定的外部公式长度当成程序号的标准性假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α X c P R a i s : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_binary_d / dj_binary_m (ω X a i s) in M using (kp_pair_l k) :=
  ⟪∃ n F r b, Ss1_formula_d(ω,a,n,F,r) ∧ i ∈ ω ∧ b ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s,b,X)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (src : Spred_d I c X P R)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

include hw in
theoremₛ Dj_query_d.binary_code_l (tr : M.TransitiveSet X)
    {T : (Fin 2 → N.Domain) → Prop} (q : Dj_query_d N T) :
    ∃ a i s, Dj_binary_d k ω X a i s ∧ ∀ x y : N.Domain,
      Ssk_wit_d I ω c X x.val a i s y.val ↔ T (Fin.cases y (fun _ => x)) := by
  obtain ⟨n,φ,ρ,d,c,read⟩ := q.binary_l
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,sat⟩ := dj_sigma_program_l Z hw src tr d c ρ
  exact ⟨a,i,s,⟨l,F,r,b,ha,iw,bw,fs⟩,fun x y => (sat x y).trans (read x y)⟩

include hw in
theoremₛ Dj_binary_d.query_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d P X) (prog : Dj_binary_d k ω X a i s) :
    Dj_query_d N (n := 2) (fun x => Ssk_wit_d I ω c X (x 1).val a i s (x 0).val) := by
  obtain_dep ⟨n,F,r,b,ha,iw,bw,fs⟩ := prog
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  let ρ : Env N 3 := ⟨fun j => [⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j,fun _ => ⟨u,ux⟩⟩
  let f : Fin 5 → Fin 2 ⊕ N.Domain :=
    Fin.cases (.inl 0) (Fin.cases (.inl 1) (fun j => .inr (ρ.bound j)))
  refine ⟨5,pr_swt_m,f,pr_swt_sigma1_l,pr_swt_closed_l,fun x => ?_⟩
  refine Iff.trans (Formula.closed_env_l _ pr_swt_closed_l ?_)
    (dj_amen_read_l Z hw oa lx src amen ((ρ.push (x 1)).push (x 0)) ha iw)
  exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))

/-- 低层对名称的第一、第二投影都只须二元查询。 -/
theoremₛ dj_names_pair_l (tr : M.TransitiveSet X) :
    Dj_query_d N (n := 3) (fun x => KPair_d M (x 0).val (x 1).val (x 2).val) := by
  let p : Formula 1 3 := kpair0_m .newest (.bound 1) (.bound 2)
  have d : p.IsDelta0 := kpair0_delta_l ..
  have cp : p.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  refine ⟨3,pr_base_m p,Sum.inl,.bounded (.pure d),pr_base_closed_l _ cp,fun x => ?_⟩
  rw [pr_base_sat_l I k src tr _ _ d]
  exact kpair0_sat_l Z.1 ..

end YesMetaZFC.SetTheory.InnerModel
