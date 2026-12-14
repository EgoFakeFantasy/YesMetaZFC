import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStandardParameter

/-! # 低层上内部公式的整张真值截面

沿用 Jensen 的原生有限赋值空间与真值表。一份公式的有限界固定后，
改变自由参数只改变赋值，并不改变表或界。全程允许模型的非标准有限码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Dj_truth_cell_d / dj_truth_cell_m (E b U u n s i D H r x) in M :=
  ⟪∃ t ∈ E, Fw_env_d(b,U,u,n,s,i,x,t) ∧ Fv_at_d(D,H,r,t)⟫

private theoremₛ dj_truth_cell_delta_l {d} (E b U u n s i D H r x : Term d) :
    (dj_truth_cell_m E b U u n s i D H r x).IsDelta0 :=
  .existsMem _ (.conj (fw_env_delta_l ..) (fv_at_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在较大相对层内读取任一给定程序在较小结构上的置换真值。
较小结构只需其载体和关系图同时属于大层。 -/
theoremₛ dj_truth_slice_l {ω A α C c U R u a l F r i s n v}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hU : M.mem U C) (hR : M.mem R C) (ha : M.mem a C)
    (hm : Smdl_d I c U R) (hu : M.mem u U) (hi : M.mem i ω)
    (code : Sformula_d I ω a l F r) (nw : M.mem n ω)
    (sf : M.IsSetFunctionFromTo I s n U) (hv : M.mem v C) (low : M.MemberSubset v U) :
    ∃ W, M.mem W C ∧ ∀ x, M.mem x W ↔ M.mem x v ∧ Ssk_wit_d I ω c U u a i s x := by
  let ow := hw.isOrdinal k
  have cl := (ja_value_closed_l K oa hC).1
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨w, hw', wnat⟩ := KPi.exists_omega_l K
  have nt j (h : M.mem j ω) := ja_natural_mem_l Z hC hU ((wnat j).mp ((hw'.eq_l Z.1 hw).symm ▸ h))
  obtain ⟨aF, hF, hr⟩ := code
  obtain_dep ⟨b,bw,bound⟩ := sbound_exists_l I Z hw hF
  obtain_dep ⟨p,pa,fp⟩ := (kpair_union_l M aF F).mpr (.inl rfl)
  have fC := tr p (tr a ha p pa) F fp
  obtain_dep ⟨L,lC,range⟩ := cl.exists_l k .range fC fC fC
  have pf : Fn0_d l L F := fn0_of_function_l k ⟨hF.2.1.2.1,hF.2.1.2.2,fun j hj => by
    obtain_dep ⟨o,jo⟩ := (hF.2.1.2.2 j).mp hj
    exact ⟨o,(range o).mpr ⟨j,jo⟩,jo⟩⟩
  have program := fb_program_of_l k hF bw bound pf
  obtain_dep ⟨E,D,H,eC,dC,hH,space,eval⟩ := ja_fv_eval_l Z hw oa hC hU hR program
  have sC := rd_finite_seq_mem_l Z hw cl hU nw (sf.mono_target_l I (tr U hU))
  let φ : Delta0UnarySchema 10 := {
    code := closedₛ dj_truth_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) .newest
    delta0 := deltaₛ dj_truth_cell_delta_l .. }
  let σ : Env M 10 := ⟨fun z => [E,b,U,u,n,s,i,D,H,r].get z,fun _ => U⟩
  have par : ∀ z, M.mem (σ.bound z) C :=
    Fin.cases eC <| Fin.cases (nt b bw) <| Fin.cases hU <| Fin.cases (tr U hU u hu) <|
    Fin.cases (nt n nw) <| Fin.cases sC <| Fin.cases (nt i hi) <| Fin.cases dC <|
    Fin.cases hH <| Fin.cases (nt r (ow.transitive l hF.1 r hr)) (fun j => j.elim0)
  obtain_dep ⟨W,wC,cut⟩ := ja_separation_l Z oa hC hv φ σ par
  have read x : φ.denote σ x ↔ Dj_truth_cell_d E b U u n s i D H r x := by
    simp only [φ,schema_read,dj_truth_cell_sat_l Z.1]
    rfl
  obtain_dep ⟨f,fill,fn⟩ := senv_fill_exists_l I Z sf hu
  obtainₛ E₀, space₀ := ⟪ω ⟶ U⟫ using I
  have bsub := ow.transitive b bw
  refine ⟨W,wC,fun x => (cut x).trans (and_congr_right fun xv => (read x).trans ?_)⟩
  obtain_dep ⟨g,upd,gn⟩ := senv_update_exists_l I Z fn hi (low x xv)
  rw [ssk_wit_decode_l I Z.1 nw sf fill upd,satisfies_decode_l I Z.1 hm ⟨aF,hF,hr⟩ space₀]
  have same t (tf : M.IsSetFunctionFromTo I t b U) (agree : Senv_agree_d I b g t) :=
    (ssat_spaces_l I Z (R := R) hF bound space₀ space bsub (fun _ h => h) hr
      ((space₀ g).mpr gn) ((space t).mpr tf) agree).trans (eval.truth_l Z hw program space hr).symm
  constructor
  · rintro ⟨t,te,env,at'⟩
    exact (same t ((space t).mp te) ((fw_env_read_l k bsub fill upd gn env.1).mp env)).mpr at'
  · intro val
    obtainₛ t, rest := ⟪g ↾ b⟫ using I
    have tf := rest.isSetFunctionFromTo gn bsub
    have agree : Senv_agree_d I b g t := fun j y hj =>
      ⟨fun h => (rest.2 j y).mpr ⟨hj,h⟩,fun h => ((rest.2 j y).mp h).2⟩
    exact ⟨t,(space t).mpr tf,(fw_env_read_l k bsub fill upd gn (fn0_of_function_l k tf)).mpr agree,
      (same t tf agree).mp val⟩

end YesMetaZFC.SetTheory.InnerModel
