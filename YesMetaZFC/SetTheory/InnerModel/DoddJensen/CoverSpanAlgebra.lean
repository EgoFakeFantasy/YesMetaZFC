import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanCombine

/-! # 同高解释系统在实际内部二元图上给出关系代数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lh : Ja_value_d A a H)
  (sys : Dj_flame_system_d k ω H η Γ) (cg : M.mem c Γ)
include hw oa lh sys cg

theoremₛ Dj_flame_system_d.algebra_l (ix : M.mem κ H) (ne : ∃ i, M.mem i κ) :
    Rj_algebra_d κ H (Dj_flame_d k ω H Γ c) := by
  have tr := ja_value_trans_l K lh
  refine ⟨tr,?_,ix,ne,?_,?_,?_,?_,?_⟩
  · intro x y z xx yx tag
    have cl := (ja_value_closed_l K oa lh).1
    obtain_dep ⟨D,dx,pair⟩ := cl.exists_l k .pair xx yx xx
    obtain_dep ⟨U,ux,sq⟩ := ja_prod_l k cl dx dx
    exact tr U ux z ((sq z).mpr ⟨x,(pair x).mpr (.inl rfl),y,(pair y).mpr (.inr rfl),tag⟩)
  · intro d dx φ dp cp P read
    obtain ⟨_,_,src,_⟩ := sys _ cg
    refine Dj_query_d.flame_board_l Z src hw tr (T := P d) ?_
    refine ⟨3,pr_base_m φ,Fin.cases (.inl 1) (Fin.cases (.inl 0) (fun _ => .inr ⟨d,dx⟩)),
      .bounded (.pure dp),pr_base_closed_l φ cp,fun x => ?_⟩
    exact (pr_base_sat_l I k src tr _ φ dp).trans (read _)
  · intro R S rp sp
    exact sys.comp_l Z hw oa lh cg rp sp
  · intro R S rp sp
    exact sys.combine_l Z hw oa lh cg rp sp (fun _ r s => r.conj_l s)
  · intro R rp
    exact sys.negative_l Z hw oa lh cg rp
  · intro R rp
    let w : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
    exact sys.combine_l Z hw oa lh cg rp rp (fun _ r _ => r.rename_l w)

end YesMetaZFC.SetTheory.InnerModel
