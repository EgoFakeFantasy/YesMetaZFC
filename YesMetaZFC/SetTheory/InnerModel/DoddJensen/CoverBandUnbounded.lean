import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLimit

/-! # 任意序数对谓词的整个低 Jensen 窗口上同像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P m : M.Domain}

theoremₛ Dj_real_d.band_unbounded_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
    (xe : M.MemberSubset X E) (xh : M.MemberSubset X H)
    (ki : M.mem κ η) (pred : ∀ x, M.mem x A → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l)
    (oa : M.IsOrdinal α) (lh : Ja_value_d A α H) (src : Spred_d I c H P R)
    (amen : Ra_closed_d P H) (ah : M.mem A H)
    (pool : Dj_band_pool_d k ω κ η c H E G) (real : Dj_real_d k κ E δ δ F j H G T L)
    (main : Dj_principal_d κ δ H G T L m) (choice : Dj_choice_d κ E G)
    (num : ∀ s, M.mem s η → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f s κ)
    (tx : M.mem t X) (tu : Rd_entry_d t u j) : Rd_entry_d t u m := by
  obtain_dep ⟨D,s,b,dx,td,tD,se,bx,inj⟩ := lx.band_finite_ball_l Z hw lim ht ki pred tx
  have sx := ja_value_ordinals_l K lim.1 lx s se
  have dh := xh _ dx
  have tr := ja_value_trans_l K lh
  obtain_dep ⟨q,qx,fq,qs⟩ := lx.band_inner_l Z lim.1 sx dx ⟨t,tD⟩ bx inj
  obtain_dep ⟨l,ls,lt⟩ := qs t tD
  obtain_dep ⟨a,ae,inj'⟩ := num s se
  have ke := real.inject.1.input_mem_of_pairMember real.move
  obtain_dep ⟨p,pe,fp,ps⟩ := real.band_surject_l Z lim.1 lx xe ke sx ⟨l,ls⟩ ae inj'
  obtain_dep ⟨f,fe,co⟩ := real.band_compose_l Z lim.1 lx xe (xe _ sx) dx pe (xe _ qx) fp fq
  have fg := pool.band_represent_l Z hw oa lh src amen ah se (tr _ (xh _ sx)) pe fp
    (tr _ dh) (xh _ qx) fq co
  have sur x (xd : M.mem x D) : ∃ i, M.mem i κ ∧ Rd_entry_d i x f := by
    obtain_dep ⟨r,rs,rx⟩ := qs x xd
    obtain_dep ⟨i,ik,ir⟩ := ps r rs
    exact ⟨i,ik,(co.value_l fp fq ir).mpr rx⟩
  obtain_dep ⟨D',_,aa⟩ := real.inject.1.2.2 D (xe _ dx)
  obtain_dep ⟨B,_,ab⟩ := main.1.2.1 D dh
  obtain_dep ⟨g,_,ee⟩ := real.inject.1.2.2 f fe
  obtain ⟨_,read⟩ := real.band_collapse_l Z main choice td aa ab fg ee co.1 sur
  obtain_dep ⟨i,ik,ix⟩ := ps l ls
  have it := (co.value_l fp fq ix).mpr lt
  obtain_dep ⟨r,_,ir⟩ := real.inject.1.2.2 i (xe i (ja_value_ordinals_l K lim.1 lx i (lim.1.transitive κ ki i ik)))
  have ru := real.band_entry_l Z ir tu ee it
  have ft := (real.band_maps_l Z aa ee co.1 sur).1
  have rd := (ft.bound_l ru).1
  obtain_dep ⟨v,_,tv⟩ := main.1.2.1 t (xh t tx)
  have rv := (read r rd v).mpr (real.band_point_l Z main ir ik rd fg it tv)
  exact (fn0_function_l k ft).1.2 r v u rv ru ▸ tv

end YesMetaZFC.SetTheory.InnerModel
