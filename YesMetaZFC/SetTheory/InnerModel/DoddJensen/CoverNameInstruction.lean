import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameProgram

/-! # 全对象语言的读名指令

传递一个二元查询程序时，以 t∈ω 表示要求正答案，以 t∉ω 表示要求
负答案。t 本身在 M 中量化，不依赖外部的真假值类型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ d B Q R c C P S D G : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_instruction_d / dj_instruction_m (ω d B c C D G a i s t) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪∃ a' i' s', Dj_binary_d(ω,B,a',i',s') ∧
    ∀ x ∈ D, ∀ u ∈ C, rd_entry0_sat_l(x,u,G) →
    ∀ y ∈ D, ∀ v ∈ C, rd_entry0_sat_l(y,v,G) →
      (Ssk_wit_d(ω,d,B,x,a',i',s',y) ↔ (t ∈ ω ↔ Ssk_wit_d(ω,c,C,u,a,i,s,v)))⟫

variable (k : M.Models KP) in
set_predicate Dj_machine_d / dj_machine_m (ω κ d B c C D G) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪Dj_core_d(ω,D) ∧ Dj_core_d(ω,G) ∧
    (∀ x ∈ D, x ∈ B) ∧ Fn0_d(D,C,G) ∧
    (∀ y ∈ C, ∃ x ∈ D, rd_entry0_sat_l(x,y,G)) ∧
    (∃ a i s, Dj_binary_d(ω,B,a,i,s) ∧
      ∀ x ∈ B, Ssk_wit_d(ω,d,B,x,a,i,s,x) ↔ x ∈ D) ∧
    (∃ a i s, Dj_binary_d(ω,B,a,i,s) ∧ ∀ x ∈ B, ∀ y ∈ B,
      x ∈ κ → (Ssk_wit_d(ω,d,B,x,a,i,s,y) ↔ y ∈ D ∧ rd_entry0_sat_l(y,x,G))) ∧
    ∀ a i s t, Dj_binary_d(ω,C,a,i,s) → Dj_instruction_d(ω,d,B,c,C,D,G,a,i,s,t)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
variable {low : Spred_d I d B Q R} {high : Spred_d I c C P S}
local_alias "L" => smdl_structure_l I (R := R) low.1.2.1
local_alias "N" => smdl_structure_l I (R := S) high.1.2.1
local_alias "SB" => {z // M.mem z B}
local_alias "SC" => {z // M.mem z C}

open scoped Classical in
private theoremₛ dj_instruction_sign_l (t : M.Domain) (law : Prop) :
    Ra_fq_sign_d (if _ : M.mem t ω then true else false) law ↔ (M.mem t ω ↔ law) := by
  classical
  split <;> rename_i e <;> simp [e,Ra_fq_sign_d]

include hw in
theoremₛ Dj_names_d.machine_l {A α} (tb : M.TransitiveSet B)
    (oa : M.IsOrdinal α) (hc : Ja_value_d A α C) (amen : Ra_closed_d P C)
    (f : Dj_names_d k ω low high D G) (idx : Dj_name_index_d k low κ D G) :
    Dj_machine_d k ω κ d B c C D G := by
  classical
  have legal := f.legal.rename_l (m := 2) (fun _ => 0)
  obtain_dep ⟨a,i,s,ha,valid⟩ := legal.binary_code_l Z hw low tb
  obtain ⟨P₁,qP,index⟩ := idx
  obtain_dep ⟨b,j,w,hb,check⟩ := qP.binary_code_l Z hw low tb
  refine ⟨f.domain,f.graph,f.sub,f.fn,f.onto,
    ⟨a,i,s,ha,fun x xb => valid ⟨x,xb⟩ ⟨x,xb⟩⟩,
    ⟨b,j,w,hb,fun x xb y yb xk => (check ⟨x,xb⟩ ⟨y,yb⟩).trans (index _ xk)⟩,?_⟩
  intro a₀ i₀ s₀ t prog
  let o : Bool := if _ : M.mem t ω then true else false
  obtain ⟨T,qT,run⟩ := f.read (prog.query_l Z hw high oa hc amen) o
  obtain_dep ⟨a',i',s',ok,step⟩ := qT.binary_code_l Z hw low tb
  refine ⟨a',i',s',ok,fun x xd u uc xu y yd v vc yv => ?_⟩
  let row : Fin 2 → SB := Fin.cases ⟨y,f.sub y yd⟩ (fun _ => ⟨x,f.sub x xd⟩)
  let top : Fin 2 → SC := Fin.cases ⟨v,vc⟩ (fun _ => ⟨u,uc⟩)
  have good : ∀ j, M.mem (row j).val D ∧ Rd_entry_d (row j).val (top j).val G :=
    Fin.cases ⟨yd,yv⟩ (Fin.cases ⟨xd,xu⟩ (fun l => l.elim0))
  exact (step (row 1) (row 0)).trans ((run row top good).trans (dj_instruction_sign_l t _))

end YesMetaZFC.SetTheory.InnerModel
