import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameTransport
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenCore

/-! # 有效低名的定义域

在归约内指定一张真正的内部有限枚举。单值性用另一个（双见证）
存在式的负回答判定；所以实际上低层只需要 Σ₁ 询问的两种符号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable (k : M.Models KP) in
private set_predicate Dj_sup_check_d / dj_sup_check_m (s n P ω) in M using k,k.1 :=
  ⟪n ∈ ω ∧ Fn0_d(n,P,s) ∧ (∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,s)) ∧
    ∀ x ∈ P, KP.ord0_sat_l(x)⟫

private theoremₛ dj_sup_check_delta_l {d} (s n P ω : Term d) :
    (dj_sup_check_m s n P ω).IsDelta0 :=
  .conj (.mem ..) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (.forallMem _ (KP.ord0_delta_l ..))))

variable {ω A α c C ρ p β B Q d R : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1
local_alias "D" => {z // M.mem z B}

theoremₛ Ra_r1_d.support_query_l (hw : M.IsOmega ω) (wr : M.mem ω ρ) :
    Dj_query_d L (n := 1) (fun x =>
      Finite_d I ω (x 0).val ∧ M.MemberSubset (x 0).val ρ) := by
  have tr := ja_value_trans_l K h.level
  have wb := ((h.height ω).mp wr).1
  let t : Formula 1 4 := dj_sup_check_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have dt : t.IsDelta0 := dj_sup_check_delta_l ..
  have ct : t.FreeClosed := dj_sup_check_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have raw : Dj_query_d L (n := 3) (fun x =>
      Dj_sup_check_d (x 0).val (x 1).val (x 2).val ω) := by
    let σ : Fin 4 → Fin 3 ⊕ D := Fin.cases (.inl 0) (Fin.cases (.inl 1)
      (Fin.cases (.inl 2) (fun _ => .inr ⟨ω,wb⟩)))
    refine ⟨4,pr_base_m t,σ,.bounded (.pure dt),pr_base_closed_l t ct,fun x => ?_⟩
    rw [pr_base_sat_l I k h.model tr _ _ dt]
    exact dj_sup_check_sat_l k ..
  refine raw.exists_l.exists_l.iff_l fun x => ?_
  change (∃ n s : D, Dj_sup_check_d s.val n.val (x 0).val ω) ↔ _
  constructor
  · rintro ⟨n,s,nw,fn,onto,ord⟩
    exact ⟨ZF.finite_image_l I Z hw ⟨n.val,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
      (fn0_function_l k fn) onto,
      fun y hy => (h.height y).mpr ⟨tr _ (x 0).property _ hy,ord y hy⟩⟩
  · rintro ⟨⟨m,mw,le⟩,sub⟩
    obtain_dep ⟨n,s,nw,_,bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
    have sb := rd_finite_seq_mem_l Z hw (ja_value_closed_l K h.index.1 h.level).1
      (x 0).property nw (bij.1.1.mono_target_l I (tr _ (x 0).property))
    exact ⟨⟨n,tr _ wb _ nw⟩,⟨s,sb⟩,nw,fn0_of_function_l k bij.1.1,bij.2,
      fun y hy => ((h.height y).mp (sub y hy)).2⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R A' S : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C A' S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1
local_alias "D" => {z // M.mem z B}


include hC in
private theoremₛ dj_duplicate_l {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed) :
    ∃ χ : Formula 1 2, Pr_sigma1_d χ ∧ χ.FreeClosed ∧
      ∀ u t : N.Domain, Formula.satisfies (dj_support_env (N := N) u (n := 1) (fun _ => t)) χ ↔
        ∃ x y, x ≠ y ∧ Dj_read_name_d N σ u t x ∧ Dj_read_name_d N σ u t y := by
  let f : Fin 3 → Fin 4 := Fin.cases 1 (Fin.cases 2 (fun _ => 3))
  let g : Fin 3 → Fin 4 := Fin.cases 0 (Fin.cases 2 (fun _ => 3))
  let e : Formula 1 4 := .neg (Formula.extensionalEq (.bound 1) (.bound 0))
  have de : e.IsDelta0 := .neg (.atom ..)
  have ce : e.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  have ca := (Definitional.Formula.freeClosed_bind_iff_of_closed
    (fun j => Term.bound (f j)) (fun _ => rfl) σ).mpr cs
  have cb := (Definitional.Formula.freeClosed_bind_iff_of_closed
    (fun j => Term.bound (g j)) (fun _ => rfl) σ).mpr cs
  obtain ⟨θ,r,v,law⟩ := dj_support_and_l.{u}
    (ds.bind_l (fun j => Term.bound (f j))) ca (ds.bind_l (fun j => Term.bound (g j))) cb
  obtain ⟨δ,d,c,read⟩ := pr_s1_guard_l.{u} (.pure de) (pr_base_closed_l _ ce) r v
  refine ⟨.existsE (.existsE δ),.existsE (.existsE d),c,fun u t => ?_⟩
  simp only [Formula.satisfies_exists_iff]
  refine exists_congr fun x => exists_congr fun y => ?_
  rw [read,law]
  apply and_congr
  · rw [pr_base_sat_l I k hs (ja_value_trans_l K hC) _ _ de]
    exact (Formula.satisfies_neg_iff ..).trans
      (not_congr ((Formula.satisfies_extensionalEq_iff_eq Z.1 ..).trans
        ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩))
  · exact and_congr
      ((Formula.satisfies_rename _ f σ).trans (Formula.closed_env_l _ cs
        (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
      ((Formula.satisfies_rename _ g σ).trans (Formula.closed_env_l _ cs
        (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))

include hw oa hC hρ in
/-- 非唯一的原始三槽关系也有精确的低层有效域。 -/
theoremₛ Ra_r1_d.legal_names_l (wr : M.mem ω ρ) {σ : Formula 1 3}
    (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed) :
    Dj_query_d L (n := 1) (fun x => (Finite_d I ω (x 0).val ∧ M.MemberSubset (x 0).val ρ) ∧
      ∃ y, ∀ z, Dj_read_name_d N σ ⟨p,pc⟩ ⟨(x 0).val,h.initial _ (x 0).property⟩ z ↔ z = y) := by
  obtain ⟨χ,d,c,dup⟩ := dj_duplicate_l Z hC hs ds cs
  obtain ⟨P,qP,a⟩ := h.amen_rows_l Z hw oa hC hρ hs pc (n := 0) (.existsE ds) cs true
  obtain ⟨Q₁,qQ,b⟩ := h.amen_rows_l Z hw oa hC hρ hs pc (n := 0) d c false
  refine ((h.support_query_l Z hw wr).conj_l (qP.conj_l qQ)).iff_l fun x =>
    and_congr_right fun small => ?_
  have sml : ∀ i, Finite_d I ω (x i).val ∧ M.MemberSubset (x i).val ρ :=
    Fin.cases small (fun i => Fin.elim0 i)
  let t : N.Domain := ⟨(x 0).val,h.initial _ (x 0).property⟩
  let u : N.Domain := ⟨p,pc⟩
  have ap : P x ↔ ∃ z, Dj_read_name_d N σ u t z := by
    refine (a x sml).trans ((Formula.satisfies_exists_iff ..).trans (exists_congr fun z => ?_))
    exact Formula.closed_env_l σ cs (funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
  have bq : Q₁ x ↔ ¬∃ y z, y ≠ z ∧ Dj_read_name_d N σ u t y ∧ Dj_read_name_d N σ u t z := by
    refine (b x sml).trans (not_congr ((Formula.closed_env_l χ c ?_).trans (dup u t)))
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  rw [ap,bq]
  constructor
  · rintro ⟨⟨y,hy⟩,no⟩
    exact ⟨y,fun z => ⟨fun hz => Classical.byContradiction fun ne => no ⟨z,y,ne,hz,hy⟩,
      fun e => e.symm ▸ hy⟩⟩
  · rintro ⟨y,q⟩
    exact ⟨⟨y,(q y).mpr rfl⟩,fun ⟨x,z,ne,hx,hz⟩ =>
      ne (((q x).mp hx).trans ((q z).mp hz).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
