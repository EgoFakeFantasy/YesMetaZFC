import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandFactor

/-! # 共同内支撑上的全部外式参数

有限元数只用来枚举外部公式的自由槽。每个槽自身的程序、自然数和索引仍是
模型内对象，所得重标后的内表属于同一支撑上的原 Σ₁ 库。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable {P G : M.Domain}

theoremₛ Dj_band_pool_d.band_common_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
    (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
    (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
    (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
    (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
    {n : Nat} (h : Fin n → M.Domain) (hg : ∀ i, M.mem (h i) G) :
    ∃ s e U, M.mem s η ∧ M.mem e E ∧ Fn0_d κ s e ∧ Dj_sigma_pool_d k ω s c H U ∧
      ∃ r : Fin n → M.Domain, (∀ i, M.mem (r i) U) ∧ (∀ i, Cp0_d κ s H e (r i) (h i)) := by
  have sub := ja_value_ordinals_l K lim.1 lx
  have low : ∀ t, M.mem t η → M.MemberSubset t H :=
    fun t te i it => xh i (sub i (lim.1.transitive t te i it))
  induction n with
  | zero =>
    obtain_dep ⟨e,ex,fe,_⟩ := lx.band_ident_l Z lim.1 (sub κ ke)
    obtain_dep ⟨U,sp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := H)
    exact ⟨κ,e,U,ke,xe e ex,fe,sp,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨s,e,U,se,ee,fe,sp,r,ru,cp⟩ := ih (fun i => h i.succ) (fun i => hg i.succ)
    obtain_dep ⟨_,t,te,d,de,b,fd,fb,rep,cb⟩ := (pool (h 0)).mp (hg 0)
    obtain_dep ⟨w,a,p,q,we,ae,px,qx,fa,fp,fq,ce,cd⟩ :=
      fr.band_join_l Z hw lim lx ht xe kn se te ee de fe fd
    obtain_dep ⟨W,wp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := w) (c := c) (X := H)
    obtain_dep ⟨V,vp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := t) (c := c) (X := H)
    obtain_dep ⟨v,vw,cv⟩ := vp.band_change_l Z hw oa lh src amen ah wp (low t te) (low w we)
      (xh q qx) fq ((vp b).mpr ⟨fb,rep⟩)
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i => sp.band_change_l Z hw oa lh src amen ah
      wp (low s se) (low w we) (xh p px) fp (ru i))
    refine ⟨w,a,W,we,ae,fa,wp,Fin.cases v u,?_,?_⟩
    · exact Fin.cases vw (fun i => (hu i).1)
    · exact Fin.cases (cb.band_refine_l fa fq cd fb cv) (fun i =>
        (cp i).band_refine_l fa fp ce ((sp (r i)).mp (ru i)).1 (hu i).2)

end YesMetaZFC.SetTheory.InnerModel
