import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStatic

/-! # 以主码取闭壳，以原基提供选择顺序

H 是所有真实闭壳之交；无需把带谓词层写成 J[V]。
内部输入 s 的整个值域用同一闭集的成员性逐点验证。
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


theoremₛ dj_window_kernel_l (ω V L : M.Domain) (sub : M.MemberSubset T Y) :
    ∃ H, Ra_sw_hull_d k ω V Y L T H := by
  obtainₛ H, read := ⟪x ∈ Y | ∀ D, T ⊆ D → Ra_sw_closed_d(ω,V,Y,L,D) → x ∈ D⟫
  have hy : M.MemberSubset H Y := fun x hx => ((read x).mp hx).1
  have min D (td : M.MemberSubset T D) (cd : Ra_sw_closed_d k ω V Y L D) :
      M.MemberSubset H D := fun x hx => ((read x).mp hx).2 D td cd
  refine ⟨H,fun x xt => (read x).mpr ⟨sub x xt,fun D td _ => td x xt⟩,⟨hy,?_⟩,min⟩
  intro u uh a n F r ha i iw b bw s fs x xy val
  refine (read x).mpr ⟨xy,?_⟩
  intro D td cd
  have inc := min D td cd
  exact cd.2 u (inc u uh) a n F r ha i iw b bw s (fs.mono_target_l I inc) x xy val

theoremₛ Ra_sw_closed_d.window_witness_l
    (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β Y L)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y)
    (h : Ra_sw_closed_d k ω V Y L H) (uh : M.mem u H)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) sy.1.2.1) n)
    (inside : ∀ i, M.mem (ρ.bound i).val H)
    (ex : ∃ x : {y // M.mem y Y}, Formula.satisfies (ρ.push x) φ) :
    ∃ x : {y // M.mem y Y}, M.mem x.val H ∧ Formula.satisfies (ρ.push x) φ := by
  obtain_dep ⟨a,m,F,r,i,b,s,ha,iw,bw,fs,test⟩ :=
    pr_s1_query_l Z hw sy (ja_value_trans_l K ly) h.1 uh hp cp ρ inside
  have uy := h.1 u uh
  have ay := ja_sformula_mem_l Z hw oa ly uy ha.1
  have choice := dj_amen_value_l Z (s := s) hw oa ly ob ord sy amen ha uy ay iw
  obtain ⟨x,selected,_⟩ := choice.2 (ex.imp fun y hy => (test y).mpr hy)
  exact ⟨x,h.2 u uh a m F r ha i iw b bw s fs x.val x.property selected,(test x).mp (choice.1 x selected)⟩

end YesMetaZFC.SetTheory.InnerModel
