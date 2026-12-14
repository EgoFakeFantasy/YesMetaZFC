import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeSupport

/-! # 真实高层值与任意原生有限名作交叉测试

序号 t、a 在高层分别命名待测对象和构造基 A；第三槽 s 本身
用作原生序数名而不再次解释。故允许高层附加谓词不等于 A。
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


theoremₛ dj_native_join_l (tr : M.TransitiveSet C) {σ : Formula 1 3}
    (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed) :
    ∃ ψ : Formula 1 4, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ ξ : Env N 4, Formula.satisfies ξ ψ ↔ ∃ x a : N.Domain,
        Dj_read_name_d N σ (ξ.bound 3) (ξ.bound 0) x ∧
        Dj_read_name_d N σ (ξ.bound 3) (ξ.bound 1) a ∧
        ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧ Ra_si_name_d a.val T W (ξ.bound 2).val x.val := by
  let f : Fin 3 → Fin 6 := Fin.cases 0 (Fin.cases 2 (fun _ => 5))
  let g : Fin 3 → Fin 6 := Fin.cases 1 (Fin.cases 3 (fun _ => 5))
  let r : Fin 3 → Fin 6 := Fin.cases 0 (Fin.cases 4 (fun _ => 1))
  let t (e : Fin 3 → Fin 6) i := Term.bound (e i)
  have closed (e : Fin 3 → Fin 6) (φ : Formula 1 3) (cφ : φ.FreeClosed) :
      (φ.bind (t e)).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr cφ
  obtain ⟨u,pu,cu,read⟩ := dj_support_and_l (ds.bind_l (t g)) (closed _ _ cs)
    (dj_native_read_sigma_l.bind_l (t r)) (closed _ _ dj_native_read_closed_l)
  obtain ⟨v,pv,cv,test⟩ := dj_support_and_l (ds.bind_l (t f)) (closed _ _ cs) pu cu
  refine ⟨.existsE (.existsE v),.existsE (.existsE pv),cv,fun ξ => ?_⟩
  have check (a x : N.Domain) :
      Formula.satisfies ((ξ.push a).push x) v ↔
        Dj_read_name_d N σ (ξ.bound 3) (ξ.bound 0) x ∧
        Dj_read_name_d N σ (ξ.bound 3) (ξ.bound 1) a ∧
        ∃ T, M.mem T C ∧ ∃ W, M.mem W C ∧ Ra_si_name_d a.val T W (ξ.bound 2).val x.val := by
    let η := (ξ.push a).push x
    refine (test η).trans (and_congr ?_ ((read η).trans (and_congr ?_ ?_)))
    · exact (Formula.satisfies_rename η f σ).trans (Formula.closed_env_l _ cs
        (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
    · exact (Formula.satisfies_rename η g σ).trans (Formula.closed_env_l _ cs
        (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
    · exact (Formula.satisfies_rename η r dj_native_read_m).trans (dj_native_read_sat_l Z hs tr _)
  simp only [Formula.satisfies_exists_iff,check]
  exact ⟨fun ⟨a,x,t⟩ => ⟨x,a,t⟩,fun ⟨x,a,t⟩ => ⟨a,x,t⟩⟩

end YesMetaZFC.SetTheory.InnerModel
