import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanStep

/-! # 将持续的单个询问截回早期窗口 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Rj_algebra_d.flame_column_l (hw : M.IsOmega ω)
    (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (rp : M.IsSetRelationOn I R ζ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (he : M.MemberSubset H E) (gap : Ra_first_gap_d R η X α E T)
    (alg : Rj_algebra_d κ H (Dj_flame_d k ω H Γ c))
    (sys : Dj_flame_system_d k ω H η Γ) (ca : M.mem c Γ)
    (code : Rj_coded_d H (Dj_flame_d k ω H Γ c) D) (ud : M.mem U D)
    (bx : M.mem B X) (ub : M.MemberSubset U B) : M.mem U X := by
  obtain ⟨h⟩ := code.chart_l
  obtain_dep ⟨i,ih,eq⟩ := h.onto U ud
  obtain_dep ⟨P,run,read⟩ := alg.span_index_l h
  obtain_dep ⟨d,dg,_,prog⟩ := run c ca (fun _ h => h)
  obtain ⟨_,_,src,amen,⟨θ,proj,above⟩,_⟩ := sys _ dg
  obtain ⟨n,φ,ρ,hp,cp,test⟩ := (prog.query_l Z src hw oa lh amen).binary_l
  have rel : M.IsSetRelationOn I R η := ⟨rp.1,fun x y xy =>
    ⟨le.1.transitive _ ze _ (rp.2 x y xy).1,le.1.transitive _ ze _ (rp.2 x y xy).2⟩⟩
  obtain_dep ⟨s,f,se,fx,inj⟩ := lx.span_index_l Z hw le ht rel B bx
  have sub := ja_value_mono_l K ea lx lh
  obtain_dep ⟨U',ux,ut,uz⟩ := proj.amen_slice_l Z lh src hw (above s se)
    (fun u uh us => gap.old se (he _ uh) (.inl us)) se le lx sub bx fx inj hp cp (ρ.push ⟨i,ih⟩)
  have match' x (xb : M.mem x B) : M.mem x U' ↔ M.mem x U := by
    have xh := alg.trans _ (sub _ bx) _ xb
    exact (uz ⟨x,xh⟩).trans ((and_iff_right xb).trans
      (((test ⟨i,ih⟩ ⟨x,xh⟩).trans (read _ xh _ ih)).trans (congrArg (M.mem x) eq).to_iff))
  have same : U' = U := by
    apply Z.1.eq_of_same_members
    intro x
    exact ⟨fun h => (match' x (ut _ h)).mp h,fun h => (match' x (ub _ h)).mpr h⟩
  exact same ▸ ux

end YesMetaZFC.SetTheory.InnerModel
