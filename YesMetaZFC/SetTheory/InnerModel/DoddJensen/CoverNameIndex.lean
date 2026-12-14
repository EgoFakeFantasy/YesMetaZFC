import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPresentationCompose
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenValues

/-! # 读名图中的实际序数

低端坐标 i 不是读名。通过上层原式在单点支持 {i} 上测试取值，
从而在低层辨认给 i 本身命名的那些 t。该测试不需原值函数属于低层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {d B Q R : M.Domain}

def Dj_name_index_d (k : M.Models KP) (low : Spred_d (kp_pair_l k) d B Q R)
    (κ D G : M.Domain) : Prop :=
  ∃ T : (Fin 2 → {x // M.mem x B}) → Prop,
    Dj_query_d (smdl_structure_l (kp_pair_l k) (R := R) low.1.2.1) T ∧
      ∀ x, M.mem (x 1).val κ → (T x ↔ M.mem (x 0).val D ∧ Rd_entry_d (x 0).val (x 1).val G)

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R P S D G : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C P S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1



variable {κ : M.Domain}

private theoremₛ dj_name_test_l {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    (tr : M.TransitiveSet C) :
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ t w u : N.Domain, Formula.satisfies
        (dj_support_env (N := N) u (n := 2) (Fin.cases t (fun _ => w))) φ ↔
          ∃ y : N.Domain, M.mem y.val w.val ∧ Dj_read_name_d N σ u t y := by
  let f : Fin 3 → Fin 4 := Fin.cases 0 (Fin.cases 1 (fun _ => 3))
  have a := ds.bind_l (fun i => Term.bound (f i))
  have b := (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun i => Term.bound (f i)) (fun _ => rfl) σ).mpr cs
  let χ : Formula 1 4 := .mem .newest (.bound 2)
  have dχ : χ.IsDelta0 := .mem ..
  have cχ : χ.FreeClosed := ⟨rfl,rfl⟩
  obtain ⟨ψ,d,c,law⟩ := pr_s1_guard_l.{u} (.pure dχ) (pr_base_closed_l _ cχ) a b
  refine ⟨.existsE ψ,.existsE d,c,fun t w u => ?_⟩
  rw [Formula.satisfies_exists_iff]
  refine exists_congr fun y => (law _).trans (and_congr ?_ ?_)
  · rw [pr_base_sat_l I k hs tr _ _ dχ]
    rfl
  · refine (Formula.satisfies_rename _ f σ).trans (Formula.closed_env_l σ cs ?_)
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

private theoremₛ dj_name_single_l :
    Dj_query_d L (n := 2) (fun x => ∀ y, M.mem y (x 0).val ↔ y = (x 1).val) := by
  let ψ : Formula 1 2 := .conj (.mem (.bound 1) .newest)
    (Formula.forallMem .newest (Formula.extensionalEq .newest (.bound 2)))
  have dψ : ψ.IsDelta0 := .conj (.mem ..) (.forallMem _ (.atom ..))
  have cψ : ψ.FreeClosed :=
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  refine (dj_amen_pure_l Z h.level h.model dψ cψ).iff_l fun x => ?_
  simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]
  change M.mem (x 1).val (x 0).val ∧ (∀ z, M.mem z (x 0).val → z = (x 1).val) ↔ _
  exact ⟨fun ⟨a,b⟩ z => ⟨b z,fun e => e.symm ▸ a⟩,fun f =>
    ⟨(f _).mpr rfl,fun y => (f y).mp⟩⟩

include hw oa hC hρ hs pc in
/-- 任意 κ⊆ρ 都可使用这一张判别式。归约参数 p 与读名量词的 p 必须相同。 -/
theoremₛ Ra_r1_d.index_reads_l (sub : M.MemberSubset κ ρ)
    {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    (hG : Dj_names_d k ω h.model hs D G)
    (ev : ∀ x : L.Domain, M.mem x.val D →
      (Finite_d I ω x.val ∧ M.MemberSubset x.val ρ) ∧
        ∀ y : N.Domain, Rd_entry_d x.val y.val G ↔
          Dj_read_name_d N σ ⟨p,pc⟩ ⟨x.val,h.initial _ x.property⟩ y) :
    Dj_name_index_d k h.model κ D G := by
  have cl := (ja_value_closed_l K h.index.1 h.level).1
  obtain ⟨φ,d,c,read⟩ := dj_name_test_l Z hs ds cs (ja_value_trans_l K hC)
  obtain ⟨P₁,qP,law⟩ := h.amen_rows_l Z hw oa hC hρ hs pc (n := 1) d c true
  have qa := (dj_name_single_l Z h).rename_l (m := 3) (Fin.cases 0 (fun _ => 2))
  have qb := qP.rename_l (m := 3) (Fin.cases 1 (fun _ => 0))
  have qc := hG.legal.rename_l (m := 2) (fun _ => 0)
  refine ⟨_,qc.conj_l (qa.conj_l qb).exists_l,fun x ik => and_congr_right fun xd => ?_⟩
  let t := x 0
  let i := x 1
  let inc : L.Domain → N.Domain := fun y => ⟨y.val,h.initial _ y.property⟩
  have ir := sub i.val ik
  have test (w : L.Domain) (sing : ∀ z, M.mem z w.val ↔ z = i.val) :
      P₁ (Fin.cases t (fun _ => w)) ↔ Rd_entry_d t.val i.val G := by
    obtain_dep ⟨o,empty,_⟩ := hw.1.1
    have fw := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw empty) (fun z => (sing z).trans
      ⟨Or.inr,fun p => p.elim (fun h₁ => (empty z h₁).elim) id⟩)
    have sw : M.MemberSubset w.val ρ := fun z hz => ((sing z).mp hz).symm ▸ ir
    have val := (ev t xd).2
    refine (law _ (Fin.cases (ev t xd).1 (fun _ => ⟨fw,sw⟩))).trans ?_
    have pre := read (inc t) (inc w) ⟨p,pc⟩
    refine Iff.trans ?_ (pre.trans ?_)
    · apply Formula.closed_env_l _ c
      exact congrArg (fun y => (dj_support_env (N := N) ⟨p,pc⟩ y).bound)
        (funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    constructor
    · rintro ⟨y,yw,ty⟩
      have eq : y = inc i := Subtype.ext ((sing y.val).mp yw)
      exact (val (inc i)).mpr (eq ▸ ty)
    · exact fun ti => ⟨inc i,(sing i.val).mpr rfl,(val (inc i)).mp ti⟩
  change (∃ w : L.Domain, (∀ z, M.mem z w.val ↔ z = i.val) ∧ P₁ (fun j =>
    Fin.cases w x (Fin.cases (motive := fun _ => Fin 3) 1 (fun _ => 0) j))) ↔ _
  have eq (w : L.Domain) : (fun j : Fin 2 =>
      Fin.cases w x (Fin.cases (motive := fun _ => Fin 3) 1 (fun _ => 0) j)) =
      Fin.cases t (fun _ => w) := funext (Fin.cases rfl (fun _ => rfl))
  constructor
  · rintro ⟨w,sing,pw⟩
    exact (test w sing).mp ((eq w) ▸ pw)
  · intro ti
    obtain_dep ⟨w,wb,pair⟩ := cl.exists_l k .pair i.property i.property i.property
    let u : L.Domain := ⟨w,wb⟩
    have sing z : M.mem z u.val ↔ z = i.val := (pair z).trans ⟨fun h₁ => h₁.elim id id,Or.inl⟩
    exact ⟨u,sing,(eq u).symm ▸ (test u sing).mpr ti⟩

end YesMetaZFC.SetTheory.InnerModel
