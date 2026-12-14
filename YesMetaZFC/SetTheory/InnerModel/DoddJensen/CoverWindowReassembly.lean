import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRebase

/-! # 以真实原像恢复主码的上层

在主码语言给出的图 f 上只要求有界初等与实际参数 B↦A；
在拉回所得的上层 F 里重新识别基谓词，绝不从截断相等推出整关系相等。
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


theoremₛ Ra_r1_d.window_reassembly_l {e W r}
    (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H)
    (sh : Spred_d I e H A W) (pr : Ra_pr1_d k ω e H θ)
    (ph : M.mem p H) (h : Ra_r1_d k ω A δ e H θ p r Y V d S)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (ht : Ra_height_d ν X) (lim : M.IsLimitOrdinal ν)
    (sx : Spred_d I c X U R)
    (f : Spred_s0map_d I c R d S j sx.1 h.model.1)
    (ba : Rd_entry_d B A j) (col : Ra_column_amen_d X U ν) :
    ∃ L F l N g b, M.IsOrdinal L ∧ Ja_value_d B L F ∧ M.MemberSubset L δ ∧
      ∃ sf : Spred_d I l F B N, Spred_s1map_d I l N e W g sf.1 sh.1 ∧
        Rd_entry_d B A g ∧ Rd_entry_d b p g ∧ Ra_pr1_d k ω l F ν ∧
        Ra_r1_gen_d k ω l F ν b ∧ Ra_r1_d k ω B L l F ν b α X U c R ∧
        ∀ x, M.mem x X → ∀ y, Rd_entry_d x y g ↔ Rd_entry_d x y j := by
  have low x (hx : M.mem x θ) := h.initial x ((h.height x).mp hx).1
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K h.level
  have th := ja_value_trans_l K lh
  have bx := f.inject.1.input_mem_of_pairMember ba
  obtain_dep ⟨t,P,base⟩ := spred_exists_l I Z ⟨B,bx⟩ (tx B bx)
  have pass := f.window_rebase_l Z sx h.model ⟨α,oa,lx⟩ ty th h.initial ba base sh
  obtain_dep ⟨T,γ,J,D,seed,og,order,hull⟩ := ra_sw_projectum_hull_l Z od hw lh low ph
  obtain_dep ⟨F,B',l,N,g,L,b,ol,lf,ld,sf,m,bp,pj,_,gen,_,red,ext,_⟩ :=
    h.pullback_projectum_l Z hw od lh sh pr og order seed hull oa lx ht lim sx f base pass col
  have bg := (ext B bx A).mpr ba
  have eq := m.inject.2 B' B A
    ((m.s0_l I).window_base_l Z sf sh (ja_value_trans_l K lf) bg) bg
  subst B'
  exact ⟨L,F,l,N,g,b,ol,lf,ld,sf,m,bg,bp,pj,gen,red,ext⟩

end YesMetaZFC.SetTheory.InnerModel
