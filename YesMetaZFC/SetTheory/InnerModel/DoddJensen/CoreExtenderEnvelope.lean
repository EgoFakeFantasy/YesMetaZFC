import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCardinal
import YesMetaZFC.SetTheory.InaccessibleEnumeration

/-! # 遗传小覆盖为整列种子提供一次投影

若目标端能枚举其遗传片段，且一列实际支撑落在该片段的某个小集合中，
则可用该集合的单射编号图所在的坐标同时恢复整列。枚举和图都在模型内；
不要求原列或它的坐标集属于核心模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X δ Y j H T F G i A α : M.Domain}

section
variable (a : Extensional M)
private set_predicate Dj_env_read_d / dj_env_read_m (κ H F i x y) in M using a :=
  ⟪∀ f ∈ H, rd_entry0_sat_l(x,f,F) → ∀ z ∈ κ, rd_entry0_sat_l(z,i,f) → rd_entry0_sat_l(y,i,f)⟫
private set_predicate Dj_env_total_d / dj_env_total_m (κ H F i) in M using a :=
  ⟪∀ x ∈ κ, ∃ y ∈ κ, Dj_env_read_d(κ,H,F,i,x,y)⟫
private set_predicate Dj_env_law_d / dj_env_law_m (κ H F i p) in M using a :=
  ⟪∀ x ∈ κ, ∀ y ∈ κ, rd_entry0_sat_l(x,y,p) → Dj_env_read_d(κ,H,F,i,x,y)⟫
end

private theoremₛ dj_env_read_delta_l {n} (κ H F i x y : Term n) : (dj_env_read_m κ H F i x y).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

private theoremₛ dj_env_total_delta_l {n} (κ H F i : Term n) : (dj_env_total_m κ H F i).IsDelta0 :=
  .forallMem _ (.existsMem _ (dj_env_read_delta_l ..))

private theoremₛ dj_env_law_delta_l {n} (κ H F i p : Term n) : (dj_env_law_m κ H F i p).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (dj_env_read_delta_l ..)))

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 若 G(u) 是一个单射图，便能由 u 和每个固定的号码恢复其原像。 -/
theoremₛ Dj_frame_d.envelope_project_l {u z f}
    (s : Dj_frame_d k κ X δ Y j) (ht : Rd_entry_d H T j)
    (fg : Rd_entry_d F G j) (tab : M.IsSetFunctionFromTo I G δ T)
    (ii : Rd_entry_d i i j) (uf : Rd_entry_d u f G)
    (inj : M.IsSetInjectionFromTo I f A α) (zd : M.mem z δ) (zi : Rd_entry_d z i f) :
    ∃ p, Dj_proj_d κ j u z p := by
  have total : Dj_env_total_d δ T G i := by
    intro x xd
    obtain_dep ⟨g,_,xg⟩ := tab.2.2 x xd
    by_cases hit : ∃ y, M.mem y δ ∧ Rd_entry_d y i g
    · obtain_dep ⟨y,yd,yi⟩ := hit
      refine ⟨y,yd,?_⟩
      intro g' _ xg' _ _ _
      exact tab.1.2 x g g' xg xg' ▸ yi
    refine ⟨x,xd,?_⟩
    intro g' _ xg' y yd yi
    obtain rfl := tab.1.2 x g g' xg xg'
    exact (hit ⟨y,yd,yi⟩).elim
  let τ (b c d e : M.Domain) : Env M 4 :=
    ⟨Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))),fun _ => b⟩
  let θ : Formula 1 4 := dj_env_total_m .newest (.bound 1) (.bound 2) (.bound 3)
  have read b c d e : Formula.satisfies (τ b c d e) θ ↔ Dj_env_total_d b c d e :=
    dj_env_total_sat_l Z.1 ..
  have transfer := s.delta (p := θ) (dj_env_total_delta_l ..)
    (by simp -implicitDefEqProofs [θ]) (τ κ H F i) (τ δ T G i)
    (Fin.cases s.move (Fin.cases ht (Fin.cases fg (fun _ => ii))))
  have choose := (read κ H F i).mp (transfer.mpr ((read δ T G i).mpr total))
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ dj_env_read_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1)
    delta0 := deltaₛ dj_env_read_delta_l .. }
  have pick x y : φ.denote (τ κ H F i) y x ↔ Dj_env_read_d κ H F i x y := readₛ dj_env_read_sat_l Z.1 ..
  have fn := s.inject.1
  obtain_dep ⟨p,px,fp,sel⟩ := s.select φ (τ κ H F i) (Fin.cases (fn.input_mem_of_pairMember s.move)
    (Fin.cases (fn.input_mem_of_pairMember ht) (Fin.cases (fn.input_mem_of_pairMember fg)
      (fun _ => fn.input_mem_of_pairMember ii)))) (by
        intro x xk
        obtain_dep ⟨y,yk,xy⟩ := choose x xk
        exact ⟨y,yk,(pick x y).mpr xy⟩)
  obtain_dep ⟨P,_,pp⟩ := fn.2.2 p px
  let ρ (a b c d e : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e)))),fun _ => a⟩
  let ψ : Formula 1 5 := dj_env_law_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat a b c d e : Formula.satisfies (ρ a b c d e) ψ ↔ Dj_env_law_d a b c d e :=
    dj_env_law_sat_l Z.1 ..
  have test := s.delta (p := ψ) (dj_env_law_delta_l ..) (by simp -implicitDefEqProofs [ψ])
    (ρ κ H F i p) (ρ δ T G i P) (Fin.cases s.move (Fin.cases ht (Fin.cases fg (Fin.cases ii (fun _ => pp)))))
  have law : Dj_env_law_d κ H F i p := fun x _ y _ xy => (pick x y).mp (sel x y xy)
  have out := (sat δ T G i P).mp (test.mp ((sat κ H F i p).mpr law))
  have ud := tab.input_mem_of_pairMember uf
  obtain_dep ⟨y,yd,uy⟩ := (s.function_l Z pp fp).2.1 u ud
  have yi := out u ud y yd uy f (tab.output_mem_of_pairMember uf) uf z zd zi
  exact ⟨p,fp,P,pp,inj.2 y z i yi zi ▸ uy⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 表 G 枚举 Hδᴷ；在 K 中任给的一个遗传小集合及其小编号界便足以
编码所有落在该集合中的内部列，包括不属于 K 的列。 -/
theoremₛ Dj_frame_d.envelope_row_l {d V : K.Domain} {S : M.Domain}
    (s : Dj_frame_d k κ X d.val Y j)
    (lim : K.IsLimitOrdinal d) (wd : M.mem ω d.val)
    (kd : M.mem κ d.val) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (hh : H_d J d V) (ht : Rd_entry_d H V.val j)
    (fg : Rd_entry_d F G j) (tab : M.IsSetBijectionFromTo I G d.val V.val)
    (fn : Fn0_d ω d.val S)
    (small : Dj_small_d k ω κ A) (hered : Dj_hered_d k ω d.val A)
    (bound : ∀ n z, Rd_entry_d n z S → M.mem z A) : Dj_joint_row_d κ d.val j S := by
  have im := dj_core_inner_l Z ω
  let x : K.Domain := ⟨A,small.1⟩
  let a : K.Domain := ⟨κ,d.property.transitive_l Z kd⟩
  obtain_dep ⟨f,inj⟩ := dj_small_core_l Z hw (a := x) (d := a) small
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have od : K.mem o d := Eq.mpr (congrArg (fun t => M.mem t d.val) eq) wd
  have xv : K.mem x V := (dj_region_l Z hw hh A).mpr hered
  obtainₛ P,prod := ⟪x ×ₖ a⟫ via l
  have pv := ZF.h_product_limit_l W ho lim od hh xv (ZF.h_ordinal_l J W lim hh (α := a) kd) prod
  have fv := ZF.h_subsets_l J W lim hh pv f fun p hp => (prod p).mpr ((fn0_of_function_l l inj.1).1 p hp)
  obtain_dep ⟨u,ud,uf⟩ := tab.2 f.val fv
  have inj' := KP.kp_injection_image_l l k Subtype.val im.inj im.full inj
  refine ⟨u,ud,?_⟩
  intro n z nz
  obtain_dep ⟨i,ia,zi⟩ := inj'.1.2.2 z (bound n z nz)
  exact s.envelope_project_l Z ht fg tab.1.1 (fix i ia) uf inj' (fn.bound_l nz).2 zi

end

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 若每个内部可数坐标集都落在 K 中一份可单射到 κ 的遗传小集内，
则单种子良基性可沿所有内部列传至 δ。 -/
theoremₛ Dj_frame_d.envelope_wf_l {d V : K.Domain}
    (s : Dj_frame_d k κ X d.val Y j) (cl : Dj_core_d k ω X)
    (lim : K.IsLimitOrdinal d) (wd : M.mem ω d.val)
    (kd : M.mem κ d.val) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (hh : H_d J d V) (ht : Rd_entry_d H V.val j)
    (fg : Rd_entry_d F G j) (tab : M.IsSetBijectionFromTo I G d.val V.val)
    (single : ∀ z, M.mem z d.val → ∀ P, (∀ x, M.mem x P ↔ x = z) → Dj_long_wf_d k ω κ j P)
    (cover : ∀ ⦃U⦄, M.MemberSubset U d.val → M.CardinalLessOrEqual I U ω →
      ∃ A, M.MemberSubset U A ∧ Dj_small_d k ω κ A ∧ Dj_hered_d k ω d.val A) :
    Dj_long_wf_d k ω κ j d.val := by
  apply s.joint_wf_l C hw cl single
  intro S fn
  obtainₛ U,ran := ⟪ranₛ(S)⟫ via fn0_function_l k fn
  have count := ZF.range_size_l I Z (hw.isOrdinal k) (ZF.exists_inclusionInjection Z I (fun _ h => h))
    (fn0_function_l k fn) ran
  have sub : M.MemberSubset U d.val := by
    intro z zu
    obtain_dep ⟨n,nz⟩ := (ran z).mp zu
    exact (fn.bound_l nz).2
  obtain_dep ⟨A,incl,sm,hered⟩ := cover sub count
  exact s.envelope_row_l Z hw lim wd kd fix hh ht fg tab fn sm hered
    (fun n z nz => incl z ((ran z).mpr ⟨n,nz⟩))

end

end YesMetaZFC.SetTheory.InnerModel
