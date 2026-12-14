import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBaseFixed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrbit

/-! # 真下降且基谓词落在投影方块时的生成参数

这里只用实际第一投影的缺码，未把任意后继缺码当成 Σ₁ 缺码。
基谓词可大至整个 θ²；附加谓词只需顺从及相对壳条件。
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


theoremₛ Dj_window_solid_d.window_generate_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y) (ay : M.mem A Y)
    (th : M.mem θ Y) (pr : Ra_pr1_d k ω d Y θ) (rel : M.IsSetRelationOn I A θ)
    (solid : Dj_window_solid_d k ω A Y V) :
    ∃ q w, M.mem q Y ∧ KPair_d M q A w ∧ Ra_r1_gen_d k ω d Y θ q := by
  obtain_dep ⟨D,miss,query⟩ := pr.2.1
  obtain_dep ⟨p,q,v,w,T,r,L,H,j,py,tag,tag',seed,orr,ord,hull,f,bij,fix,qp⟩ :=
    solid.window_base_fixed_l Z hw oa ly sy amen ay th pr.1 rel query miss
  have low := ja_value_trans_l K ly θ th
  obtain_dep ⟨β,B,ob,_,sub,_,lb,ht⟩ := ja_pr1_layer_l Z hw oa ly low pr
  have lim := ja_pr1_limit_l Z hw oa ly low pr
  exact ⟨q,w,f.inject.1.input_mem_of_pairMember qp,tag',
    hull.window_self_l Z hw oa ly sy amen ob lb ht sub lim py tag orr ord seed f bij fix qp⟩

end YesMetaZFC.SetTheory.InnerModel
