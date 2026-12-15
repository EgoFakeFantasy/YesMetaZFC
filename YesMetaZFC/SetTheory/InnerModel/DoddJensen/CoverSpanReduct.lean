import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanPad

/-! # 任意实际前层高度上的程序表及单谓词载体 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ σ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


/-- 这里只建 `Ra_r1_d` 的载体、身高、主码与模型，不宣称 σ 等于第一投影。 -/
theoremₛ dj_span_reduct_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (ba : M.MemberSubset β α) (lh : Ja_value_d R α H) (lb : Ja_value_d R β B)
    (mul : M.IsOrdinalMultiplication I σ ω β) (ls : M.IsLimitOrdinal σ)
    (c p : M.Domain) :
    ∃ Q d W, Ra_r1_d k ω R α c H σ p β B Q d W := by
  have ht := ja_height_l Z hw ob mul lb
  have sub : M.MemberSubset σ B := fun x xs => ((ht x).mp xs).1
  obtain_dep ⟨Q,code⟩ := ra_mc_exists_l Z (c := c) (C := H) (ρ := σ) (p := p) hw
  have qb : M.MemberSubset Q B := by
    intro q hq
    obtain_dep ⟨x,t,j,s,tag,key,xr,⟨b,bw,fs⟩,z,i,a,n,F,r,iw,idx,num,ha,_⟩ := (code q).mp hq
    have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    have xb := sub x xr
    have cl := (ja_value_closed_l K ob lb).1
    obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
    have jb := ja_natural_mem_l Z lb xb ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
    have sb := rd_finite_seq_mem_l Z hw cl xb bw (fs.mono_target_l I sub)
    balance [cl .opair, rd_opair_value_l, Z.1, cl]
  obtain_dep ⟨x,xs⟩ := ls.2.1
  obtain_dep ⟨d,W,out⟩ := spred_exists_l I Z ⟨x,sub x xs⟩ qb
  exact ⟨Q,d,W,⟨⟨ob,ba,mul⟩,ja_value_mono_l K ba lb lh,lb,ht,code,out⟩⟩

end YesMetaZFC.SetTheory.InnerModel
