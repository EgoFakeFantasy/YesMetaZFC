import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanHit

/-! # Strictly low projections contradict the large trace, with no regularity at the target -/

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



theoremₛ Dj_lift_d.span_narrow_l
    (g₀ : Dj_lift_d k ω μ δ κ τ η D q A Φ)
    (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (amen : Ra_closed_d P H) (solid : Dj_window_solid_d k ω R H P)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y q → Rd_entry_d x y j)
    (law : ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ (ξ : Env N n) (ν : Env N₂ n), (∀ i, Rd_entry_d (ξ.bound i).val (ν.bound i).val j) →
      ∀ {t t' U U'}, Rd_entry_d t t' j → Rd_entry_d U U' j →
      (∀ x : N.Domain, M.mem x.val U ↔ M.mem x.val t ∧ Formula.satisfies (ξ.push x) φ) →
      ∀ y : N₂.Domain, M.mem y.val U' ↔ M.mem y.val t' ∧ Formula.satisfies (ν.push y) φ)
    (proj : Ra_pr1_d k ω c H θ) (te : M.mem θ η) : False := by
  obtain ⟨φ,hp,cp,p,B,ph,bx,names⟩ :=
    solid.span_names_l Z src hw le lx oa lh ea ze pred amen proj te
  have rp : M.IsSetRelationOn I R η := ⟨pred.1,fun x y xy =>
    ⟨le.1.transitive _ ze _ (pred.2 x y xy).1,le.1.transitive _ ze _ (pred.2 x y xy).2⟩⟩
  obtain_dep ⟨σ,e,se,ex,inj⟩ := lx.span_index_l Z hw le ht rp B bx
  have sub := ja_value_mono_l K ea lx lh
  have f := m.span_element_l Z src dst (ja_value_closed_l K oa lh).1 law
  have small : Dj_hit_d k ω μ j σ := by
    obtain_dep ⟨U,cu,sm,cover⟩ := g₀.small σ se
    refine ⟨U,cu,sm,?_⟩
    intro x xs y xy
    have xe := le.1.transitive _ se _ xs
    obtain_dep ⟨z,xz⟩ := g₀.toLr_map_d.value_l (g₀.subLevel x (g₀.transLevel η g₀.index x xe))
    exact f.inject.1.1.2 x z y (same x xe z xz) xy ▸ cover x xs z xz
  obtain_dep ⟨p',pl,pp⟩ := m.graph.2.1 p ph
  let ν : Env N₂ 1 := ⟨fun _ => ⟨p',pl⟩,fun _ => ⟨p',pl⟩⟩
  obtain_dep ⟨G,cg,read⟩ := dj_span_image_l Z dst hw m.target cl cq ct hp cp ν
  have big : Dj_hit_d k ω μ j η := by
    apply m.span_hit_l C hw ct small (sub _ bx)
      (sub _ (ja_value_ordinals_l K le.1 lx σ se)) (sub _ ex) inj cg
    intro x _ y xy
    obtain ⟨xh,yl⟩ := m.graph.bound_l xy
    obtain_dep ⟨s,sb,test⟩ := names x xh
    have sh := m.source _ (sub _ bx) _ sb
    obtain_dep ⟨u,ul,su⟩ := m.graph.2.1 s sh
    have spec (z : N₂.Domain) : Rd_entry_d u z.val G ↔ z.val = y :=
      (read ⟨u,ul⟩ z).trans (dj_span_avoid_l Z src dst m.source m.target f hp cp
        ⟨p,ph⟩ ⟨s,sh⟩ ⟨x,xh⟩ ⟨p',pl⟩ ⟨u,ul⟩ ⟨y,yl⟩ pp su xy test z)
    exact ⟨s,u,sb,su,(spec ⟨y,yl⟩).mpr rfl,fun z zl => (spec ⟨z,zl⟩).mp⟩
  obtain_dep ⟨U,cu,sm,cover⟩ := big
  exact g₀.large ⟨U,cu,sm,fun x xe y xy => cover x xe y (same x xe y xy)⟩

end YesMetaZFC.SetTheory.InnerModel
