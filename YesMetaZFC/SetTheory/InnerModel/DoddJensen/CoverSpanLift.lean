import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanNames
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLowName
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaNames

/-! # 首投影在窗高时直接在原基谓词上构造全部低名 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z

theoremₛ Spred_d.span_self_l (hw : M.IsOmega ω) (tr : M.TransitiveSet H) :
    ∃ D, Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t H ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y := by
  have q : Dj_query_d N (n := 2) (fun x => (x 0).val = (x 1).val) := by
    let p : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    have dp : p.IsDelta0 := .atom ..
    have cp : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    refine ⟨2,pr_base_m p,fun i => .inl i,.bounded (.pure dp),
      pr_base_closed_l p cp,fun x => ?_⟩
    exact (pr_base_sat_l I k src tr _ p dp).trans (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  obtain_dep ⟨D,read⟩ := q.span_question_l Z src hw tr (X := H) (T := Eq) (fun _ h => h)
  exact ⟨D,q.iff_l (fun x => (read _ (x 0).property _ (x 1).property).symm),
    fun y yh => ⟨y,yh,(read _ yh _ yh).mpr rfl,fun u uh hit => ((read _ yh _ uh).mp hit).symm⟩⟩

theoremₛ Ra_pr1_d.span_base_names_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X) (ht : Ra_height_d η X)
    (gap : Ra_first_gap_d R η X a H T) (pred : M.IsSetRelationOn I R η)
    (base : Spred_d I c H R V) (proj : Ra_pr1_d k ω c H η) :
    ∃ D, Dj_query_d (smdl_structure_l I (R := V) base.1.2.1) (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val D) ∧
      ∀ y, M.mem y H → ∃ t, M.mem t X ∧ Rd_entry_d t y D ∧
        ∀ u, M.mem u H → Rd_entry_d t u D → u = y := by
  have tr := ja_value_trans_l K gap.level
  by_cases same : η = a
  · subst a
    obtain rfl := ja_value_unique_l K lx gap.level
    exact Spred_d.span_self_l Z base hw tr
  have ea : M.mem η a := by
    rcases KP.ordinal_trichotomy_l k le.1 gap.ordinal with h | lt | gt
    · exact (same h).elim
    · exact lt
    · exact (KP.mem_irrefl_d k a (gap.above _ gt)).elim
  have eh := ja_value_ordinals_l K gap.ordinal gap.level _ ea
  have closed := ja_value_closed_l K gap.ordinal gap.level
  have bound x (xr : M.mem x R) : ∃ i, M.mem i η ∧ ∃ l, M.mem l η ∧ KPair_d M x i l := by
    obtain_dep ⟨i,l,il⟩ := pred.1 x xr
    have h := pred.2 i l ⟨x,il,xr⟩
    exact ⟨i,h.1,l,h.2,il⟩
  obtain_dep ⟨D,dh,sq⟩ := ja_prod_l k closed.1 eh eh
  have rh := closed.2 D dh R (show Ra_cut_d R D R from
    ⟨fun x xr => ⟨(sq x).mpr (bound x xr),xr⟩,fun _ _ h => h⟩)
  obtain_dep ⟨W,miss,query⟩ := proj.2.1
  obtain_dep ⟨s,os,es⟩ := KP.ordinal_successor_l k le.1
  have sub := os.transitive η es.predecessor_mem
  have sh := rd_succ_closed_l k closed.1 eh es
  obtain_dep ⟨p,gen⟩ := dj_sigma_generated_l Z hw gap.ordinal gap.level bound base os (tr _ sh)
    (fun x h => sub x (ra_limit_omega_l Z hw le x h)) sub es.predecessor_mem miss query
  have ph : M.mem p H := by
    obtain_dep ⟨_,_,_,_,_,_,_,seed,hull⟩ := gen
    exact hull.1 _ ((seed p).mpr (.inr rfl))
  obtain_dep ⟨q,qh,_,names⟩ := gen.window_low_name_l Z hw gap.ordinal gap.level le.1 lx ht le
    (ja_value_mono_l K gap.above lx gap.level)
    (fun i h => ((es i).mp h).imp_right (Z.1.eq_of_same_members i η)) rh ph base eh
  refine Spred_d.span_cells_l Z base hw tr (ja_value_mono_l K gap.above lx gap.level) qh
    pr_sp_name_sigma1_l pr_sp_name_closed_l ?_
  intro y yh
  obtain_dep ⟨t,tx,_,_,read⟩ := names y yh
  exact ⟨t,tx,read⟩

theoremₛ dj_span_query_base_l (tr : M.TransitiveSet H) (mark : R = P ∨ M.mem R H) :
    Dj_query_d N (n := 2) (fun x => M.mem (x 0).val R) := by
  rcases mark with rfl | rh
  · refine ⟨1,.mem .newest .newest,fun _ => .inl 0,.bounded (.predicate _),⟨rfl,rfl⟩,fun x => ?_⟩
    exact (Formula.satisfies_mem_iff ..).trans (spred_read_l I k src (x 0).val (x 0).val).1
  · exact (dj_span_query_mem_l Z src tr).arg_l (m := 2)
      (Fin.cases (.inl 0) (fun _ => .inr ⟨R,rh⟩))

end YesMetaZFC.SetTheory.InnerModel
