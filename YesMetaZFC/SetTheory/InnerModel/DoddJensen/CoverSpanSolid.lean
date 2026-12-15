import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanCarrier

/-! # 固基凝聚给出小窗内的真实短名，兼容非元素附谓词 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ Dj_window_solid_d.span_names_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (lx : Ja_value_d R η X)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (proj : Ra_pr1_d k ω c H θ) (te : M.mem θ η) :
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧ ∃ q B, M.mem q H ∧ M.mem B X ∧
      ∀ x, M.mem x H → ∃ t, M.mem t B ∧
        ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = q →
          (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x) := by
  have xh := ja_value_mono_l K ea lx lh
  obtain_dep ⟨β,B,σ,be,lb,sx,mul,ls,zs,ts⟩ := lx.span_carrier_l Z hw le ze te
  have ob := le.1.mem be
  have ba := oa.transitive β (ea β be)
  have zh := xh _ (ja_value_ordinals_l K le.1 lx _ ze)
  have th := xh _ (ja_value_ordinals_l K le.1 lx _ te)
  have rh := dj_window_base_mem_l Z oa lh pred zh
  have rel : M.IsSetRelationOn I R σ := by
    refine ⟨pred.1,fun x y xy => ?_⟩
    obtain ⟨xz,yz⟩ := pred.2 x y xy
    exact ⟨ls.1.transitive _ zs _ xz,ls.1.transitive _ zs _ yz⟩
  obtain_dep ⟨D,query,miss⟩ := proj.span_pad_l Z (ja_value_closed_l K oa lh).1 th
    (ls.1.transitive _ ts)
  obtain_dep ⟨p,q,v,w,T,r,L,G,j,ph,tag,_,seed,orr,ord,hull,f,bij,fix,qp⟩ :=
    solid.window_base_fixed_l Z hw oa lh src amen rh (xh σ sx) ls.1 rel query miss
  obtain_dep ⟨Q,d,W,red⟩ := dj_span_reduct_l Z hw ob ba lh lb mul ls c q
  have gen := hull.window_self_l Z hw oa lh src amen ob lb red.height red.initial ls ph
    tag orr ord seed f bij fix qp
  obtain ⟨φ,hp,cp,names⟩ := red.window_names_l Z hw oa lh src amen ls gen
  refine ⟨φ,hp,cp,q,B,f.inject.1.input_mem_of_pairMember qp,ja_value_mem_l K be lb lx,?_⟩
  intro x xx
  obtain_dep ⟨t,tx,_,_,test⟩ := names x xx
  exact ⟨t,tx,test⟩

end YesMetaZFC.SetTheory.InnerModel
