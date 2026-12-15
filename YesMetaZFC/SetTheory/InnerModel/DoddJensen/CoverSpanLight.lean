import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanHull

/-! # 严格小投影只需附加谓词和基谓词的两路有界保持 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ζ ν p κ δ η α β t H L μ B A F τ q P Q i σ a b : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
variable (dst : Spred_d I d L Q W)
local_alias "N₂" => smdl_structure_l I (R := W) dst.1.2.1
include hw



theoremₛ Dj_lift_d.span_light_l {l N₀ e P₀}
    (g₀ : Dj_lift_d k ω μ δ κ τ η D q A Φ)
    (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (ob : M.IsOrdinal b) (ll : Ja_value_d S b L) (cs : Dj_core_d k ω S)
    (f : Spred_s0map_d I c V d W j src.1 dst.1)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y q → Rd_entry_d x y j)
    (inf : M.IsInfiniteCardinal I ω μ)
    (cq : Dj_core_d k ω Q)
    (sx : Spred_d I l H R N₀) (sy : Spred_d I e L S P₀)
    (base : Spred_s0map_d I l N₀ e P₀ j sx.1 sy.1)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (proj : Ra_pr1_d k ω c H θ) (te : M.mem θ η) : False := by
  obtain ⟨φ,hp,cp,p,B,ph,bx,names⟩ :=
    solid.span_names_l Z src hw le lx oa lh ea ze pred amen proj te
  have hit := g₀.span_seed_l C hw src dst le ht lx ze pred lh ea ob ll cs f same bx
  have sub := ja_value_mono_l K ea lx lh
  obtain_dep ⟨T,r,J,G,seed,orr,ord,hull,reach⟩ := dj_span_hull_l Z src hw oa lh amen hp cp
    ph (ja_value_trans_l K lh _ (sub _ bx)) names
  obtain_dep ⟨U,cu,ul,sm,cover⟩ := hit.window_seed_l C hw inf (cs.jensen_l Z hw ob ll)
    f.inject.1 (fun _ _ _ h => h) ph seed
  obtain_dep ⟨Z',cz,zm,_,all⟩ := hull.window_envelope_l C hw inf cs cq oa lh ob ll
    orr ord sx sy base src dst f amen reach cu ul sm cover
  apply g₀.large
  refine ⟨Z',cz,zm,fun x xe y xy => all x ?_ y (same x xe y xy)⟩
  exact sub _ (ja_value_ordinals_l K le.1 lx x xe)

end YesMetaZFC.SetTheory.InnerModel
