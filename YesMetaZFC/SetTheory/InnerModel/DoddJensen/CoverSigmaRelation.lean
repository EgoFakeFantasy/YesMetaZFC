import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaPairs

/-! # 低层上的二元关系及所有切片同像

目标关系是 K 中真实的一张表。局部回答在每个 s 及 j(s) 上精确；
公式可带原层 X 中的任意参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L β Y δ j A T F m S d V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 先在源层取真方块，再用有界公式把同一个运算传到目标。 -/
theoremₛ Dj_frame_d.slice_product_l (r : Dj_frame_d k κ L δ A j)
    {s s'} (ss : Rd_entry_d s s' j) :
    ∃ t t', M.mem t L ∧ Rd_entry_d t t' j ∧ M.IsCartesianProduct I t s s ∧ M.IsCartesianProduct I t' s' s' := by
  have sl := r.inject.1.input_mem_of_pairMember ss
  obtain_dep ⟨t,tl,p⟩ := r.closed.exists_l k .prod sl sl sl
  obtain_dep ⟨u,_,tu⟩ := r.inject.1.2.2 t tl
  let q := rd_graph_m .prod (.newest : Term 2) .newest .newest (.bound 1)
  let ρ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have law x y : Formula.satisfies (ρ x y) q ↔ Rd_fun_d .prod x x x y := rd_graph_sat_l k ..
  have test := r.delta (p := q) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ s t) (ρ s' u) (Fin.cases ss (fun _ => tu))
  have lift {x y} (h : Rd_fun_d .prod x x x y) : M.IsCartesianProduct I y x x :=
    fun w => (h w).trans ⟨fun ⟨a,b,ha,hb,tag⟩ => ⟨a,ha,b,hb,tag⟩,
      fun ⟨a,ha,b,hb,tag⟩ => ⟨a,b,ha,hb,tag⟩⟩
  exact ⟨t,u,tl,tu,lift p,lift ((law s' u).mp (test.mp ((law s t).mpr p)))⟩

variable (hw : M.IsOmega ω) (ke : M.mem κ β) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal β) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R β L α X Y)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (no : ∀ s, M.mem s β → ∀ p, ¬ Ra_generated_d k ω R X s p)
  (ll : Ja_value_d R β L)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

variable (real : Dj_real_d k κ L δ δ A j X G T F)
  (choice : Dj_choice_d κ L G) (main : Dj_principal_d κ δ X G T F m)
  (sv : Rd_entry_d R S m) (dst : Spred_d I d T S V)
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
include hw ke wk le rel gap src pool no ll real main choice sv dst


theoremₛ Dj_real_d.sigma_relation_l
    (cs : Dj_core_d k ω S) (ca : Dj_core_d k ω A) (ta : M.TransitiveSet A)
    (index : ∀ t, M.mem t L → ∃ f, M.mem f L ∧ M.IsSetInjectionFromTo I f t κ)
    (same : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y m)
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env N n) (η : Env P n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val m) :
    ∃ Q, Dj_core_d k ω Q ∧ M.IsSetRelationOn I Q A ∧
      (∀ x y : P.Domain, M.mem x.val A → M.mem y.val A →
        (Rd_entry_d x.val y.val Q ↔ Formula.satisfies ((η.push x).push y) φ)) ∧
      ∀ s s', Rd_entry_d s s' j → ∃ U W, M.mem U L ∧ M.mem W A ∧ Rd_entry_d U W j ∧
        M.IsSetRelationOn I U s ∧ M.IsSetRelationOn I W s' ∧
        (∀ x y : N.Domain, M.mem x.val s → M.mem y.val s →
          (Rd_entry_d x.val y.val U ↔ Formula.satisfies ((ρ.push x).push y) φ)) ∧
        ∀ x y, M.mem x s' → M.mem y s' → (Rd_entry_d x y W ↔ Rd_entry_d x y Q) := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K gap.level) _
    (ja_value_ordinals_l K gap.ordinal gap.level _ (gap.above _ ke))
  obtain_dep ⟨b,ob,lt⟩ := real.sigma_level_l Z hw gap.ordinal gap.level src pool sub choice main sv dst
  have tt := ja_value_trans_l K lt
  have cl := (ja_value_closed_l K ob lt).1
  obtain_dep ⟨J,sq⟩ := KP.kprod_exists_l k A A
  obtain ⟨ψ,ds,cc,read⟩ := dj_sigma_pairs_l Z hp cp
  obtain_dep ⟨Q,cq,qj,cut⟩ := cs.sigma_cut_l Z hw ⟨b,ob,lt⟩ dst
    (ca.product_l Z hw ca sq) ds cc η
  obtain ⟨relQ,test⟩ := read dst tt cl η sq qj cut
  refine ⟨Q,cq,relQ,test,fun s s' ss => ?_⟩
  obtain_dep ⟨t,t',tl,move,p,p'⟩ := real.toDj_frame_d.slice_product_l Z ss
  obtain_dep ⟨f,fl,inj⟩ := index _ tl
  obtain_dep ⟨U,W,ul,wa,uw,ut,wt,left,right⟩ :=
    real.indexed_slice_l Z hw ke wk le rel gap src pool no ll choice main sv dst same move fl inj ds cc ρ η par
  obtain ⟨relU,law⟩ := read src (ja_value_trans_l K gap.level)
    (ja_value_closed_l K gap.ordinal gap.level).1 ρ p ut left
  obtain ⟨relW,hit⟩ := read dst tt cl η p' wt right
  refine ⟨U,W,ul,wa,uw,relU,relW,law,fun x y hx hy => ?_⟩
  have st := (main.1.bound_l (same _ _ ss)).2
  have sa := real.inject.1.output_mem_of_pairMember ss
  let u : P.Domain := ⟨x,tt _ st _ hx⟩
  let v : P.Domain := ⟨y,tt _ st _ hy⟩
  exact (hit u v hx hy).trans (test u v (ta _ sa _ hx) (ta _ sa _ hy)).symm

end YesMetaZFC.SetTheory.InnerModel
