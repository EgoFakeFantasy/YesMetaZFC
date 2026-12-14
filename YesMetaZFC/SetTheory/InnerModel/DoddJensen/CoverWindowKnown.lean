import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrder
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLowSlots
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenMaster
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution

/-! # 内程序的低参数单值定义域 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (k : M.Models KP) in
set_predicate Dj_window_known_d / dj_window_known_m (ω c X B p x) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ a n F r i m s, Ss1_formula_d(ω,a,n,F,r) ∧ i ∈ ω ∧ m ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s,m,B) ∧
    ∀ z ∈ X, Ssk_wit_d(ω,c,X,p,a,i,s,z) ↔ esp_eq(z,x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X U R)
local_alias "N" => smdl_structure_l I (R := R) sx.1.2.1

include Z

theoremₛ dj_window_known_l
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (sub : M.MemberSubset B X) (nb : M.MemberSubset ω B) (px : M.mem p X)
    {x : M.Domain}
    (q : Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 1)
      (fun z => (z 0).val = x)) :
    Dj_window_known_d k ω c X B p x := by
  obtain_dep ⟨u,_,uw⟩ := hw.1.1
  obtain ⟨d,φ,ρ,hp,cp,inside,last,read⟩ := q.unary_l (e := ⟨u,sub u (nb u uw)⟩) (nb u uw)
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,eq⟩ :=
    pr_s1_default_query_l Z hw sx tx sub px (nb u uw) hp cp ρ inside (congrArg Subtype.val last)
  exact ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,fun y yh => (eq ⟨y,yh⟩).trans (read ⟨y,yh⟩)⟩

theoremₛ Dj_window_known_d.syntax_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d U X) (sub : M.MemberSubset B X)
    (cl : Rd_closed_d B) (nb : M.MemberSubset ω B) (px : M.mem p X)
    {x : M.Domain} (q : Dj_window_known_d k ω c X B p x) :
    Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 1)
      (fun z => (z 0).val = x) := by
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,eq⟩ := q
  have ab := rd_sformula_mem_l Z hw cl nb ha.1
  have ib := nb i iw
  have sb := rd_finite_seq_mem_l Z hw cl ib mw fn
  let cst (z : M.Domain) (zb : M.mem z B) : Fin 1 ⊕ Option {y : N.Domain // M.mem y.val B} :=
    .inr (.some ⟨⟨z,sub z zb⟩,zb⟩)
  let arg : Fin 5 → Fin 1 ⊕ Option {y : N.Domain // M.mem y.val B} :=
    fun j => [.inl 0,.inr none,cst a ab,cst i ib,cst s sb].get j
  refine ⟨5,pr_swt_m,arg,pr_swt_sigma1_l,pr_swt_closed_l,fun z => ?_⟩
  let ρ : Env N 5 := ⟨fun j => Sum.elim z (dj_window_slot_d ⟨p,px⟩) (arg j),fun _ => ⟨p,px⟩⟩
  exact (dj_amen_read_l Z hw oa lx sx amen ρ ha iw).trans (eq _ (z 0).property)

end YesMetaZFC.SetTheory.InnerModel
