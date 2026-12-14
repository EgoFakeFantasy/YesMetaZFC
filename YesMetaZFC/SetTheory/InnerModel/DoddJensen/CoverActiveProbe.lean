import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveLevel

/-! # 有界测度测试的逐代表提升

不假定目标参数在某个常值集合像中。对每个传递测试域 B，原层先取
实际见证池 L，再将其测度截面和有界断言视作同一个存在公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R D D' E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1

variable (push : Dj_table_push_d k src dst m) (st : Dj_stage_d D X R)
  (tt : M.TransitiveSet T) (dt : M.mem D' T) (dd : Rd_entry_d D D' m)
include push st tt dt dd

/-- 在目标任意传递小域上转移具有有界见证池的测试。 -/
theoremₛ Dj_table_push_d.probe_l (test : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    {φ : Formula 1 5} (dφ : φ.IsDelta0) (cφ : φ.FreeClosed)
    (read : ∀ ρ : Env M 5, Formula.satisfies ρ φ ↔
      test (ρ.bound 4) (ρ.bound 3) (ρ.bound 1) (ρ.bound 0))
    (get : ∀ B, M.mem B X → M.TransitiveSet B → M.mem D B →
      ∃ L, M.mem L X ∧ ∀ U W, Ra_cut_d R B U → Ra_cut_d R L W → test D B U W)
    {B} (bt : M.mem B T) (tb : M.TransitiveSet B) (db : M.mem D' B) :
    ∃ U W, Ra_cut_d S B U ∧ M.MemberSubset W S ∧ test D' B U W := by
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have tx := ja_value_trans_l K lx
  have close := ja_value_closed_l K oa lx
  let θ : Formula 1 5 := .conj (Formula.isTransitive (.bound 3)) (.mem (.bound 4) (.bound 3))
  have dθ : θ.IsDelta0 := .conj (Formula.isTransitive_delta0 _) (.mem ..)
  have cθ : θ.FreeClosed := ⟨Formula.isTransitive_freeClosed (.bound 3 : Term 5) rfl,rfl,rfl⟩
  let χ : Formula 1 2 := .existsE (.existsE (.existsE
    (.imp (pr_base_m θ) (.conj (pr_cut_m (.bound 3) (.bound 1))
      (.conj (pr_cut_m (.bound 2) (.bound 0)) (pr_base_m φ))))))
  have hc : Pr_sigma1_d χ := .existsE (.existsE (.existsE
    (.bounded (.imp (.pure dθ) (.conj (.cut ..) (.conj (.cut ..) (.pure dφ)))))))
  have cc : χ.FreeClosed := ⟨pr_base_closed_l _ cθ,pr_cut_closed_l _ _ rfl rfl,
    pr_cut_closed_l _ _ rfl rfl,pr_base_closed_l _ cφ⟩
  let ρ : Env N 1 := ⟨fun _ => ⟨D,st.index⟩,fun _ => ⟨D,st.index⟩⟩
  let η : Env P 1 := ⟨fun _ => ⟨D',dt⟩,fun _ => ⟨D',dt⟩⟩
  have all (b : N.Domain) : Formula.satisfies (ρ.push b) χ := by
    by_cases ok : M.TransitiveSet b.val ∧ M.mem D b.val
    · obtain_dep ⟨l,hl,law⟩ := get b.val b.property ok.1 ok.2
      obtain_dep ⟨u,cu⟩ := ra_cut_exists_l k R b.val
      obtain_dep ⟨w,cw⟩ := ra_cut_exists_l k R l
      refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨l,hl⟩,
        (Formula.satisfies_exists_iff ..).mpr ⟨⟨u,close.2 _ b.property _ cu⟩,
        (Formula.satisfies_exists_iff ..).mpr ⟨⟨w,close.2 _ hl _ cw⟩,
        (Formula.satisfies_imp_iff ..).mpr fun _ => (Formula.satisfies_conj_iff ..).mpr
          ⟨(pr_cut_term_sat_l I k src tx _ _ _).mpr cu,(Formula.satisfies_conj_iff ..).mpr
          ⟨(pr_cut_term_sat_l I k src tx _ _ _).mpr cw,
          (pr_base_sat_l I k src tx _ _ dφ).mpr ((read _).mpr (law u w cu cw))⟩⟩⟩⟩⟩
    · refine (Formula.satisfies_exists_iff ..).mpr ⟨b,
        (Formula.satisfies_exists_iff ..).mpr ⟨b,(Formula.satisfies_exists_iff ..).mpr
        ⟨b,(Formula.satisfies_imp_iff ..).mpr fun bad => False.elim (ok ?_)⟩⟩⟩
      obtain ⟨tr,mem⟩ := (Formula.satisfies_conj_iff ..).mp
        ((pr_base_sat_l I k src tx _ _ dθ).mp bad)
      exact ⟨(Formula.satisfies_isTransitive_iff ..).mp tr,(Formula.satisfies_mem_iff ..).mp mem⟩
  obtain ⟨l,sl⟩ := (Formula.satisfies_exists_iff ..).mp (push hc cc ρ η (fun _ => dd) all ⟨B,bt⟩)
  obtain ⟨u,su⟩ := (Formula.satisfies_exists_iff ..).mp sl
  obtain ⟨w,seq⟩ := (Formula.satisfies_exists_iff ..).mp su
  have sat := (Formula.satisfies_imp_iff ..).mp seq
    ((pr_base_sat_l I k dst tt _ _ dθ).mpr ((Formula.satisfies_conj_iff ..).mpr
      ⟨(Formula.satisfies_isTransitive_iff ..).mpr tb,(Formula.satisfies_mem_iff ..).mpr db⟩))
  obtain ⟨s1,s2⟩ := (Formula.satisfies_conj_iff ..).mp sat
  obtain ⟨s3,s4⟩ := (Formula.satisfies_conj_iff ..).mp s2
  have cl : Ra_cut_d S l.val w.val := (pr_cut_term_sat_l I k dst tt _ _ _).mp s3
  exact ⟨u.val,w.val,(pr_cut_term_sat_l I k dst tt _ _ _).mp s1,fun x xw => (cl.1 x xw).2,
    (read _).mp ((pr_base_sat_l I k dst tt _ _ dφ).mp s4)⟩

end YesMetaZFC.SetTheory.InnerModel
