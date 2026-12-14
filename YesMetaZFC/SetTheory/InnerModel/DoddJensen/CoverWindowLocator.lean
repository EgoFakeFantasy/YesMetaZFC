import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowKnownHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName

/-! # 把低域上任意输入列与程序压成一个内部有限序数名 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ dj_window_locator_l {v}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (ob : M.IsOrdinal β) (lb : Ja_value_d A β B) (ht : Ra_height_d θ B)
    (sub : M.MemberSubset B X) (nb : M.MemberSubset ω B)
    (px : M.mem p X) (tag : KPair_d M p A v) :
    let N := smdl_structure_l I (R := R) sx.1.2.1
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ x, Dj_window_known_d k ω c X B p x →
        ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t θ ∧
          ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
            (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x) := by
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let H : Formula 1 11 := .conj (kpair0_m (.bound 10) (.bound 6) (.bound 7))
    (.conj (ra_si_name_m (.bound 6) (.bound 4) (.bound 5) (.bound 9) (.bound 3))
      (rt_tuple0_m (fun j : Fin 3 => .bound ⟨j.val,by omega⟩) (.bound 3)))
  let arg : Fin 5 → Term 11 := fun j => .bound (([8,10,0,1,2] : List (Fin 11)).get j)
  have delta : H.IsDelta0 := .conj (kpair0_delta_l ..)
    (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..))
  have closed : H.FreeClosed := ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, rt_tuple0_closed_l _ _ (fun _ => rfl) rfl⟩
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure delta) (pr_base_closed_l H closed)
    (pr_swt_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) pr_swt_m).mpr pr_swt_closed_l)
  refine ⟨rt_exists_m 8 ψ,hψ.rt_exists_l (n := 8),(rt_exists_closed_l _).mpr cψ,?_⟩
  intro x name
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,uniq⟩ := name
  have tx := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K ob lb).1
  have ab := rd_sformula_mem_l Z hw cl nb ha.1
  have ib := nb i iw
  have sb := rd_finite_seq_mem_l Z hw cl ib mw fn
  let row : Fin 3 → {y // M.mem y B} := fun j => [⟨a,ab⟩,⟨i,ib⟩,⟨s,sb⟩].get j
  obtain_dep ⟨z,data⟩ := rt_tuple_exists_l k (fun j => (row j).val)
  have zb := rd_tuple_mem_l k cl data (fun j => (row j).property)
  obtain_dep ⟨t,tb,fin,ord,T,tB,W,wB,code⟩ := ra_si_name_cover_l Z hw ob lb zb
  refine ⟨t,tb,fin,fun y hy => (ht y).mpr ⟨ja_value_trans_l K lb t tb y hy,ord y hy⟩,?_⟩
  intro ξ nt pe
  let e (w : Fin 8 → N.Domain) := rt_push_d ξ 8 w
  let f (w : Fin 8 → N.Domain) (j : Fin 3) := w ⟨j.val,by omega⟩
  let η (w : Fin 8 → N.Domain) : Env N 5 :=
    ⟨fun j => [ξ.bound 0,ξ.bound 2,w 0,w 1,w 2].get j,ξ.free⟩
  have run w : Formula.satisfies (e w) ψ ↔
      (KPair_d M p (w 6).val (w 7).val ∧
        Ra_si_name_d (w 6).val (w 4).val (w 5).val t (w 3).val ∧
        Rt_tuple_d (fun j => (f w j).val) (w 3).val) ∧ Formula.satisfies (η w) pr_swt_m := by
    refine (read (e w)).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k sx tx _ _ delta,← pe,← nt]
      simp only [H,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,ra_si_name_sat_l k,rt_tuple0_sat_l Z.1,pr_eval_l]
      rfl
    · refine (Formula.satisfies_bind_closed_l ⟨pr_swt_m,pr_swt_closed_l⟩ _ (.bound 10) arg).trans ?_
      apply Formula.closed_env_l _ pr_swt_closed_l
      funext j
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) j
  have value (w : Fin 8 → N.Domain) (aa : (w 0).val = a) (ii : (w 1).val = i) (ss : (w 2).val = s) :
      Formula.satisfies (η w) pr_swt_m ↔ (ξ.bound 0).val = x := by
    have ok : Ss1_formula_d I ω (w 0).val n F r := aa.symm ▸ ha
    have nat : M.mem (w 1).val ω := ii.symm ▸ iw
    refine (dj_amen_read_l Z hw oa lx sx amen (η w) ok nat).trans ?_
    change Ssk_wit_d I ω c X (ξ.bound 2).val (w 0).val (w 1).val (w 2).val (ξ.bound 0).val ↔ _
    rw [pe,aa,ii,ss]
    exact uniq _ (ξ.bound 0).property
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨w,hw'⟩
    obtain ⟨⟨pair,read',packed⟩,truth⟩ := (run w).mp hw'
    have same := (kpair_injective_l M pair tag).1
    have eq := rt_tuple_inj_l ((ra_si_name_unique_l Z hw (same ▸ read') code) ▸ packed) data
    exact (value w (congrFun eq 0) (congrFun eq 1) (congrFun eq 2)).mp truth
  · intro eq
    obtain_dep ⟨a₁,ap,aa⟩ := (kpair_union_l M tag A).mpr (.inl rfl)
    obtain_dep ⟨b,bp,vb⟩ := (kpair_union_l M tag v).mpr (.inr rfl)
    let w : Fin 8 → N.Domain := fun j => [⟨a,sub a ab⟩,⟨i,sub i ib⟩,⟨s,sub s sb⟩,
      ⟨z,sub z zb⟩,⟨T,sub T tB⟩,⟨W,sub W wB⟩,⟨A,tx a₁ (tx p px a₁ ap) A aa⟩,⟨v,tx b (tx p px b bp) v vb⟩].get j
    exact ⟨w,(run w).mpr ⟨⟨tag,code,data⟩,(value w rfl rfl rfl).mpr eq⟩⟩

end YesMetaZFC.SetTheory.InnerModel
