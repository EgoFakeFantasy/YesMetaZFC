import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameInstruction

/-! # 从内部指令恢复二元询问与有序对

有序对的左、右投影可以分开询问；真实有序对的单射性把两份答案合为
对同一对象的判定。因此机器无需给任意元数分别储存外部的编译器。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ d B Q R c C P S D G A β : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lb : Ja_value_d A β B)
  (low : Spred_d I d B Q R) (al : Ra_closed_d Q B) (high : Spred_d I c C P S)
  (tc : M.TransitiveSet C) (m : Dj_machine_d k ω κ d B c C D G)
local_alias "L" => smdl_structure_l I (R := R) low.1.2.1
local_alias "N" => smdl_structure_l I (R := S) high.1.2.1
local_alias "SB" => {z // M.mem z B}
local_alias "SC" => {z // M.mem z C}

include hw ob lb al m in
theoremₛ Dj_machine_d.legal_l : Dj_query_d L (n := 1) (fun x => M.mem (x 0).val D) := by
  obtain_dep ⟨a,i,s,prog,read⟩ := m.2.2.2.2.2.1
  exact ((prog.query_l Z hw low ob lb al).rename_l (m := 1) (fun _ => 0)).iff_l
    fun x => read _ (x 0).property

include hw ob lb al m in
theoremₛ Dj_machine_d.index_l : Dj_name_index_d k low κ D G := by
  obtain_dep ⟨a,i,s,prog,read⟩ := m.2.2.2.2.2.2.1
  exact ⟨_,prog.query_l Z hw low ob lb al,fun x => read _ (x 1).property _ (x 0).property⟩

include hw ob lb al tc m in
theoremₛ Dj_machine_d.binary_l {F : (Fin 2 → SC) → Prop} (q : Dj_query_d N F) (o : Bool) :
    ∃ T : (Fin 2 → SB) → Prop, Dj_query_d L T ∧
      ∀ (x : Fin 2 → SB) (y : Fin 2 → SC),
        (∀ i, M.mem (x i).val D ∧ Rd_entry_d (x i).val (y i).val G) →
        (T x ↔ Ra_fq_sign_d o (F y)) := by
  obtain_dep ⟨a,i,s,prog,read⟩ := q.binary_code_l Z hw high tc
  obtain_dep ⟨t,tag⟩ : ∃ t, M.mem t ω ↔ o = true := by
    cases o with
    | true =>
      obtain_dep ⟨e,_,ew⟩ := hw.1.1
      exact ⟨e,iff_of_true ew rfl⟩
    | false => exact ⟨ω,iff_of_false (KP.mem_irrefl_d k ω) (by decide)⟩
  obtain_dep ⟨b,j,w,ins,law⟩ := m.2.2.2.2.2.2.2 a i s t prog
  refine ⟨_,ins.query_l Z hw low ob lb al,fun x y good => ?_⟩
  have h := law _ (good 1).1 _ (y 1).property (good 1).2 _ (good 0).1 _ (y 0).property (good 0).2
  have eq : (Fin.cases (y 0) (fun _ => y 1) : Fin 2 → SC) = y :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  refine h.trans ?_
  rw [tag,read (y 1) (y 0)]
  refine (iff_congr Iff.rfl (Iff.of_eq (congrArg F eq))).trans ?_
  cases o <;> simp [Ra_fq_sign_d]

include hw ob lb al high tc m in
theoremₛ Dj_machine_d.pair_l :
    ∃ T : (Fin 3 → SB) → Prop, Dj_query_d L T ∧
      ∀ (x : Fin 3 → SB) (y : Fin 3 → SC),
        (∀ i, M.mem (x i).val D ∧ Rd_entry_d (x i).val (y i).val G) →
        (T x ↔ KPair_d M (y 0).val (y 1).val (y 2).val) := by
  have pair := dj_names_pair_l Z high tc
  let left : Fin 3 → Fin 3 := Fin.cases 1 (Fin.cases 2 (fun _ => 0))
  let right : Fin 3 → Fin 3 := Fin.cases 1 (Fin.cases 0 (fun _ => 2))
  obtain ⟨U,qU,u⟩ := m.binary_l Z hw ob lb low al high tc
    ((pair.rename_l left).exists_l (n := 2)) true
  obtain ⟨V,qV,v⟩ := m.binary_l Z hw ob lb low al high tc
    ((pair.rename_l right).exists_l (n := 2)) true
  let l : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 1)
  let r : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
  refine ⟨_,(qU.rename_l l).conj_l (qV.rename_l r),fun x y good =>
    (and_congr (u _ (fun i => y (l i)) (fun i => good (l i)))
      (v _ (fun i => y (r i)) (fun i => good (r i)))).trans ?_⟩
  change ((∃ z : SC, KPair_d M (y 0).val (y 1).val z.val) ∧
    (∃ z : SC, KPair_d M (y 0).val z.val (y 2).val)) ↔ _
  constructor
  · rintro ⟨⟨z,h⟩,⟨w,g⟩⟩
    have eq := (kpair_injective_l M h g).2
    exact eq ▸ h
  · exact fun h => ⟨⟨y 2,h⟩,⟨y 1,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
