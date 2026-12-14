import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName

/-! # 同基谓词上的有限名逐点读回

直接展开 PredicateFirstProgramName 的三槽式：在此基谓词就是实际
层的谓词，故元组的名字和回放所读的是同一谓词。这里不引入
第一投影或第一归约假设。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


def dj_window_name_env {N : Structure.{u}} (ξ : Env N 3) (v : Fin 4 → N.Domain) :
    Env N 6 := ⟨fun j => [ξ.bound 0,v 0,v 1,v 2,v 3,ξ.bound 2].get j, ξ.free⟩

theoremₛ dj_window_name_read_l {z}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (la : Ja_value_d R α H)
    (src : Spred_d I c H R S)
    (ξ : Env (smdl_structure_l I (R := S) src.1.2.1) 3)
    (v : Fin 4 → {y // M.mem y H}) (th : M.mem T H) (wh : M.mem W H)
    (code : Ra_si_name_d R T W (ξ.bound 1).val z)
    (data : Rt_tuple_d (fun j => (v j).val) z) :
    Formula.satisfies ξ pr_sp_name_m ↔
      Formula.satisfies (dj_window_name_env ξ v) pr_sp_replay_m := by
  let tr := ja_value_trans_l K la
  let f (a : Fin 8 → {y // M.mem y H}) (j : Fin 4) := a ⟨j.val, by omega⟩
  let ρ (a : Fin 8 → {y // M.mem y H}) (b : Fin 3 → {y // M.mem y H}) :=
    rt_push_d (rt_push_d ξ 8 a) 3 b
  let desc : Formula 1 14 := .conj (pr_cut_m (.bound 8) (.bound 10))
    (pr_base_m (.conj (ra_si_name_m (.bound 10) (.bound 8) (.bound 9) (.bound 12) (.bound 7))
      (rt_tuple0_m (fun j : Fin 4 => .bound ⟨3+j.val, by omega⟩) (.bound 7))))
  let u : Fin 9 → Term 14 := fun j => .bound (([0,1,2,3,4,5,6,11,13] : List (Fin 14)).get j)
  let run := pr_sp_replay_body_m (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8)
  have parts a b : Formula.satisfies (ρ a b) desc ↔ Ra_cut_d R (a 5).val (a 7).val ∧
      Ra_si_name_d (a 7).val (a 5).val (a 6).val (ξ.bound 1).val (a 4).val ∧
      Rt_tuple_d (fun i => (f a i).val) (a 4).val := by
    unfold desc
    rw [Formula.satisfies_conj_iff, pr_cut_term_sat_l I k src tr,
      pr_base_sat_l I k src tr _ _ (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..))]
    simp only [Formula.satisfies_conj_iff, ra_si_name_sat_l k, rt_tuple0_sat_l Z.1, pr_eval_l]
    rfl
  have replay a : (∃ b, Formula.satisfies (ρ a b) run) ↔
      Formula.satisfies (dj_window_name_env ξ (f a)) pr_sp_replay_m := by
    rw [pr_sp_replay_m, rt_exists_sat_l]
    apply exists_congr
    intro b
    let w : Fin 9 → Term 9 := fun j => .bound (([0,1,2,4,5,6,7,3,8] : List (Fin 9)).get j)
    refine pr_sp_replay_body_congr_l k src tr _ _ u w ?_
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))))))
  change Formula.satisfies ξ (rt_exists_m 8 (rt_exists_m 3 (.conj desc run))) ↔ _
  simp only [rt_exists_sat_l, Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨a,b,d,r⟩
    obtain ⟨cut,name,tag⟩ := (parts a b).mp d
    have same := name.congr_l Z (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy))
    have ez := ra_si_name_unique_l Z hw same code
    have eq := rt_tuple_inj_l (ez ▸ tag) data
    have ev : f a = v := funext fun j => Subtype.ext (congrFun eq j)
    exact ev ▸ (replay a).mp ⟨b,r⟩
  · intro ok
    obtain_dep ⟨D,cut⟩ := ra_cut_exists_l k R T
    have dh := (ja_value_closed_l K oa la).2 T th D cut
    have zh := tr T th z code.output_l.2
    let a : Fin 8 → {y // M.mem y H} := fun j =>
      [v 0,v 1,v 2,v 3,⟨z,zh⟩,⟨T,th⟩,⟨W,wh⟩,⟨D,dh⟩].get j
    have va : f a = v := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))
    obtain_dep ⟨b, hr⟩ := (replay a).mpr (va.symm ▸ ok)
    exact ⟨a,b,(parts a b).mpr ⟨cut, code.congr_l Z (fun y hy =>
      (((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)).symm), va.symm ▸ data⟩,hr⟩


end YesMetaZFC.SetTheory.InnerModel
