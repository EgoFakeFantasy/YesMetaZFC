import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeCross

/-! # 有效名表落在低层的部分可在低层查询

对于真实第一归约给出的名表 G:D→C，在 B 内直接读
“t 的值正是给定的低层对象 y”。合法性只要求 t∈D；
不要求所有高层对象有低层值。
-/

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


include hw oa hC hρ in
theoremₛ Ra_r1_d.native_graph_l (wr : M.mem ω ρ) (ab : M.mem A B)
    {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    (f : Dj_names_d k ω h.model hs D G)
    (good : ∀ x : L.Domain, M.mem x.val D →
      (Finite_d I ω x.val ∧ M.MemberSubset x.val ρ) ∧
        ∀ y : N.Domain, Rd_entry_d x.val y.val G ↔
          Dj_read_name_d N σ ⟨p,pc⟩ ⟨x.val,h.initial _ x.property⟩ y) :
    Dj_query_d L (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G) := by
  let inc (y : L.Domain) : N.Domain := ⟨y.val,h.initial _ y.property⟩
  obtain_dep ⟨a,ad,ha⟩ := f.onto A (h.initial _ ab)
  let b : L.Domain := ⟨a,f.sub _ ad⟩
  obtain ⟨ψ,dψ,cψ,test⟩ := dj_native_join_l Z hs (ja_value_trans_l K hC) ds cs
  obtain ⟨T,qT,run⟩ := h.amen_rows_l Z hw oa hC hρ hs pc (n := 2) dψ cψ true
  let r : Fin 3 → Fin 3 ⊕ L.Domain :=
    Fin.cases (.inl 1) (Fin.cases (.inr b) (fun _ => .inl 0))
  let pair : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
  have qt := qT.arg_l r
  have qy := (dj_native_read_query_l Z h.level h.model ab).rename_l pair
  have qs := (h.support_query_l Z hw wr).rename_l (fun _ => (0 : Fin 3))
  have leg := f.legal.rename_l (fun _ => (1 : Fin 3))
  refine ((leg.conj_l (qs.conj_l (qy.conj_l qt))).exists_l).iff_l fun x => ?_
  let t := x 0
  let y := x 1
  let v (s : L.Domain) : Fin 3 → L.Domain := fun i => Sum.elim (Fin.cases s x) id (r i)
  have eq (s : L.Domain) (td : M.mem t.val D) (small : Finite_d I ω s.val ∧ M.MemberSubset s.val ρ) :
      T (v s) ↔ ∃ z : N.Domain, Rd_entry_d t.val z.val G ∧
        ∃ U, M.mem U C ∧ ∃ W, M.mem W C ∧ Ra_si_name_d A U W s.val z.val := by
    have test' := (run (v s) (Fin.cases (good t td).1
      (Fin.cases (good b ad).1 (fun _ => small)))).trans
      (test (dj_support_env (N := N) ⟨p,pc⟩ (fun i => inc (v s i))))
    refine test'.trans (exists_congr fun z => ?_)
    constructor
    · rintro ⟨z',tz,bz,u,uc,w,wc,name⟩
      have same := (fn0_function_l k f.fn).1.2 a z'.val A ((good b ad).2 z' |>.mpr bz) ha
      exact ⟨((good t td).2 z).mpr tz,u,uc,w,wc,same ▸ name⟩
    · rintro ⟨tz,u,uc,w,wc,name⟩
      exact ⟨inc ⟨A,ab⟩,((good t td).2 z).mp tz,((good b ad).2 _).mp ha,u,uc,w,wc,name⟩
  constructor
  · rintro ⟨s,td,small,⟨U,ub,W,wb,name⟩,ok⟩
    obtain ⟨z,tz,_,_,_,_,code⟩ := (eq s td small).mp ok
    exact ra_si_name_unique_l Z hw code name ▸ tz
  · intro ty
    have td := (f.fn.bound_l ty).1
    obtain_dep ⟨s,sb,fin,ord,U,ub,W,wb,name⟩ :=
      ra_si_name_cover_l Z hw h.index.1 h.level y.property
    have small : M.MemberSubset s ρ := fun z zs =>
      (h.height z).mpr ⟨ja_value_trans_l K h.level _ sb z zs,ord z zs⟩
    exact ⟨⟨s,sb⟩,td,⟨fin,small⟩,⟨U,ub,W,wb,name⟩,
      (eq ⟨s,sb⟩ td ⟨fin,small⟩).mpr ⟨inc y,ty,U,h.initial _ ub,W,h.initial _ wb,name⟩⟩

end YesMetaZFC.SetTheory.InnerModel
