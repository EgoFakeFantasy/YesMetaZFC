import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorDescent
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable

/-! # 长幂中谓词代表的真实可数交

只要求源端正行各含背景 δ 的一条 club。代表是背景中的 κ 行函数，
不要求它本身在源前鼠模型里，也不要求目标由常值像共尾覆盖。
先对一枚目标正集取 κ 个 club 的交，再在背景中对整条 ω 列取交。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ δ X Y j A G T F m U V C d : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_part_row_d / dj_part_row_m (a g i B) in M using e :=
  ⟪i ∈ a → rd_entry0_sat_l(i,B,g)⟫

variable (e : Extensional M) in
private set_predicate Dj_club_pull_d / dj_club_pull_m (m P i B) in M using e :=
  ⟪∀ t, rd_entry0_sat_l(i,t,P) → ∀ x ∈ B, ∀ y, rd_entry0_sat_l(x,y,m) → y ∈ t⟫

variable (Z₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l Z₀
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
  (kd : M.mem κ δ) (club : Oc_club_filter_d δ C)
  (real : Dj_real_d k κ X δ δ Y j A G T F)
  (main : Dj_principal_d κ δ A G T F m)
  (color : Dj_table_color_d δ j G F U V)
  (positive : M.MemberSubset U C) (vt : M.MemberSubset V T)
include Z₀ hw wd reg kd club real main color positive vt

namespace Dj_real_d

/-- 一枚正代表已含有某条原指标 club 的逐点像。 -/
theoremₛ active_club_l {t} (tv : M.mem t V) :
    ∃ B, M.mem B C ∧ ∀ x, M.mem x B → ∀ y, Rd_entry_d x y m → M.mem y t := by
  obtain_dep ⟨z,rep⟩ := real.onto_l Z (vt t tv)
  obtain_dep ⟨a,b,ab,zb,hit⟩ := color _ z.member _ z.index t rep
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => z.fn),fun _ => a⟩
  let φ : BinarySchema 2 := ⟨closedₛ dj_part_row_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i B : φ.denote ρ i B ↔ Dj_part_row_d a z.fn i B := by
    simp only [φ,schema_eval,dj_part_row_sat_l Z.1]
    rfl
  obtain_dep ⟨R,fn,good⟩ := ZFC.uniformize_formula_l I Z₀ φ ρ (X := κ) (Y := C) (by
    intro i ik
    by_cases ia : M.mem i a
    · obtain_dep ⟨B,_,ib⟩ := (real.functions _ z.member).2.1 i ik
      exact ⟨B,positive B ((hit i ia B ib).mpr tv),(read i B).mpr (fun _ => ib)⟩
    · exact ⟨δ,(club δ).mpr ⟨fun _ h => h,δ,oc_self_club_l reg.isLimitOrdinal,fun _ h => h⟩,
        (read i δ).mpr (fun h => (ia h).elim)⟩)
  obtain_dep ⟨B,hB,meet⟩ := oc_filter_small_inter_l Z₀ hw wd reg kd club (fn0_of_function_l k fn)
  refine ⟨B,(club B).mpr ⟨hB.1.1,B,hB,fun _ h => h⟩,?_⟩
  intro x xb y xy
  obtain_dep ⟨g,gg,con,_⟩ := ((main.2 _ _).mp xy).2
  let η : Env M 2 := ⟨Fin.cases y (fun _ => t),fun _ => t⟩
  have yes := real.mem_l Z (.bound (0 : Fin 2)) (.bound 1) rfl rfl _ z.index
    (Fin.cases g (fun _ => z.fn)) (Fin.cases gg (fun _ => z.member)) η
    (Fin.cases (real.const_at_l Z main z.index gg con xy) (fun _ => rep))
  have support : Dj_at_seed_d j z.pt (fun i => M.mem i a) := ⟨a,b,ab,zb,fun _ h => h⟩
  obtain_dep ⟨i,⟨ik,ia⟩,eq⟩ := real.realize_l Z
    (real.inter_l Z (real.principal_l Z z.index) support) yes
  obtain_dep ⟨B',_,ib⟩ := fn.2.2 i ik
  exact (eq (Fin.cases (motive := fun _ : Fin 2 => M.Domain) x (fun _ => B')) (Fin.cases (con i ik)
    (fun _ => (read i B').mp (good i B' ib) ia))).mp (meet i B' ib x xb)

/-- 对模型中的任意 ω 列正集，给出同一条 club 的逐点像。 -/
theoremₛ active_sequence_l {P} (seq : Fn0_d ω V P) :
    ∃ B, Oc_club_d δ B ∧ ∀ i t, Rd_entry_d i t P →
      ∀ x, M.mem x B → ∀ y, Rd_entry_d x y m → M.mem y t := by
  let ρ : Env M 2 := ⟨Fin.cases m (fun _ => P),fun _ => m⟩
  let φ : BinarySchema 2 := ⟨closedₛ dj_club_pull_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i B : φ.denote ρ i B ↔ Dj_club_pull_d m P i B := by
    simp only [φ,schema_eval,dj_club_pull_sat_l Z.1]
    rfl
  obtain_dep ⟨R,fn,good⟩ := ZFC.uniformize_formula_l I Z₀ φ ρ (X := ω) (Y := C) (by
    intro i iw
    obtain_dep ⟨t,tv,it⟩ := seq.2.1 i iw
    obtain_dep ⟨B,bc,all⟩ := real.active_club_l Z₀ hw wd reg kd club main color positive vt tv
    refine ⟨B,bc,(read i B).mpr ?_⟩
    intro u iu
    exact (fn0_function_l k seq).1.2 i t u it iu ▸ all)
  obtain_dep ⟨B,hB,meet⟩ := oc_filter_small_inter_l Z₀ hw wd reg wd club (fn0_of_function_l k fn)
  refine ⟨B,hB,?_⟩
  intro i t it x xb
  obtain_dep ⟨B',_,ib⟩ := fn.2.2 i (seq.bound_l it).1
  exact (read i B').mp (good i B' ib) t it x (meet i B' ib x xb)

/-- 这只支付可数完备性。可迭代性仍需独立建立前鼠模型的层与测度公理。 -/
theoremₛ active_cc_l (s : Dj_bounded_map_d A T m) (dd : Rd_entry_d δ d m) :
    Dj_cc_d ω d V := by
  intro P seq
  obtain_dep ⟨B,hB,meet⟩ := real.active_sequence_l Z₀ hw wd reg kd club main color positive vt seq
  obtain_dep ⟨x,xb,_⟩ := hB.2 ω wd
  have xd := hB.1.1 x xb
  obtain_dep ⟨y,_,xy⟩ := main.1.2.1 x (s.source δ (main.1.bound_l dd).1 x xd)
  refine ⟨y,(s.member_l xy dd).mp xd,fun i t it => meet i t it x xb y xy⟩

end Dj_real_d
end YesMetaZFC.SetTheory.InnerModel
