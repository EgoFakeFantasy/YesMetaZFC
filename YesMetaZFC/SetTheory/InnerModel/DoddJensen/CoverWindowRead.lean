import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowMarked
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenRecord
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameGraph

/-! # 在任一顺从谓词层上统一读出所选参数的名字

不沿用原参数的程序。对有唯一取值的内部 Σ₁ 码，把 (a,i,s)
直接压成低层内的有限序数集，以有界证书 Ra_ns 检查后再运行原生程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_r1_d.window_names_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (h : Ra_r1_d k ω A α c X θ p β B Q d S)
    (lim : M.IsLimitOrdinal θ) (names : Ra_r1_gen_d k ω c X θ p) :
    let N := smdl_structure_l I (R := R) sx.1.2.1
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ x, M.mem x X → ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t θ ∧
        ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
          (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x) := by
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let H : Formula 1 7 := ra_ns_m (.bound 0) (.bound 5) (.bound 1) (.bound 2) (.bound 3)
  let arg : Fin 5 → Term 7 := fun j => .bound (([4,6,1,2,3] : List (Fin 7)).get j)
  have delta : H.IsDelta0 := ra_ns_delta_l ..
  have closed : H.FreeClosed := by balance [ra_ns_m_freeClosed, Eq.refl]
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure delta) (pr_base_closed_l H closed) (pr_swt_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) pr_swt_m).mpr pr_swt_closed_l)
  refine ⟨rt_exists_m 4 ψ,hψ.rt_exists_l (n := 4),(rt_exists_closed_l _).mpr cψ,?_⟩
  intro x xx
  have tx := ja_value_trans_l K lx
  have low : M.MemberSubset θ B := fun z zt => ((h.height z).mp zt).1
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,uniq⟩ := names x xx
  obtain_dep ⟨W,t,wb,tb,fin,small,code⟩ := ja_ns_exists_l Z hw h.index.1 h.level lim
    (ra_limit_omega_l Z hw lim) low iw mw ha fn
  refine ⟨t,tb,fin,small,?_⟩
  intro ξ nt pe
  let e (v : Fin 4 → N.Domain) := rt_push_d ξ 4 v
  let w (v : Fin 4 → N.Domain) : Env N 5 :=
    ⟨fun j => [ξ.bound 0,ξ.bound 2,v 1,v 2,v 3].get j,ξ.free⟩
  have run (v : Fin 4 → N.Domain) : Formula.satisfies (e v) ψ ↔
      Ra_ns_d k (v 0).val t (v 1).val (v 2).val (v 3).val ∧ Formula.satisfies (w v) pr_swt_m := by
    refine (read (e v)).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k sx tx _ _ delta]
      dsimp only [H]
      rw [ra_ns_sat_l k,← nt]
      rfl
    · refine (Formula.satisfies_bind_closed_l ⟨pr_swt_m,pr_swt_closed_l⟩ _ (.bound 6) arg).trans ?_
      apply Formula.closed_env_l _ pr_swt_closed_l
      funext j
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) j
  have value (v : Fin 4 → N.Domain) (hcode : Ra_ns_d k (v 0).val t (v 1).val (v 2).val (v 3).val) :
      Formula.satisfies (w v) pr_swt_m ↔ (ξ.bound 0).val = x := by
    obtain ⟨aa,ii,ss⟩ := hcode.unique_l Z hw code
    have ok : Ss1_formula_d I ω (v 1).val n F r := aa.symm ▸ ha
    have nat : M.mem (v 2).val ω := ii.symm ▸ iw
    refine (dj_amen_read_l Z hw oa lx sx amen (w v) ok nat).trans ?_
    change Ssk_wit_d I ω c X (ξ.bound 2).val (v 1).val (v 2).val (v 3).val (ξ.bound 0).val ↔ _
    rw [pe,aa,ii,ss]
    exact uniq _ (ξ.bound 0).property
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨row,truth⟩ := (run v).mp hv
    exact (value v row).mp truth
  · intro eq
    have wx := h.initial W wb
    let v : Fin 4 → N.Domain := fun j =>
      [⟨W,wx⟩,⟨a,tx W wx a code.1⟩,⟨i,tx W wx i code.2.1⟩,⟨s,tx W wx s code.2.2.1⟩].get j
    exact ⟨v,(run v).mpr ⟨code,(value v code).mpr eq⟩⟩

end YesMetaZFC.SetTheory.InnerModel
