import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPrimary

/-! # 把第一主码的真实逆壳读回其相对可构造宇宙

不要求原壳固定任何标准参数；只使用恢复的上层真图。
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


theoremₛ Ra_r1_d.window_inverse_l {e W r}
    (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H)
    (sh : Spred_d I e H A W) (pr : Ra_pr1_d k ω e H θ)
    (ph : M.mem p H) (h : Ra_r1_d k ω A δ e H θ p r Y V d S)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (ht : Ra_height_d ν X) (lim : M.IsLimitOrdinal ν)
    (sx : Spred_d I c X U R)
    (f : Spred_s0map_d I c R d S j sx.1 h.model.1)
    (ba : Rd_entry_d B A j) (col : Ra_column_amen_d X U ν) :
    Ja_member_d B U := by
  obtain_dep ⟨L,F,l,N,g,b,ol,lf,_,sf,m,bg,bp,_,_,red,_⟩ :=
    h.window_reassembly_l Z hw od lh sh pr ph oa lx ht lim sx f ba col
  have bf := m.inject.1.input_mem_of_pairMember bg
  exact red.window_master_l Z hw ol lf sf (ja_value_closed_l K ol lf)
    ⟨L,F,ol,lf,bf⟩ (m.inject.1.input_mem_of_pairMember bp)

end YesMetaZFC.SetTheory.InnerModel
