import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanPocket

/-! # 由小段覆盖和纯有界保持得到任一低名域的覆盖 -/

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



theoremₛ Dj_lift_d.span_seed_l
    (g₀ : Dj_lift_d k ω μ δ κ τ η D q A Φ)
    (le : M.IsLimitOrdinal η) (ht : Ra_height_d η X) (lx : Ja_value_d R η X)
    (ze : M.mem ζ η) (pred : M.IsSetRelationOn I R ζ)
    (lh : Ja_value_d R a H) (ea : M.MemberSubset η a)
    (ob : M.IsOrdinal b) (ll : Ja_value_d S b L) (cs : Dj_core_d k ω S)
    (f : Spred_s0map_d I c V d W j src.1 dst.1)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y q → Rd_entry_d x y j)
    (bx : M.mem B X) : Dj_hit_d k ω μ j B := by
  have rp : M.IsSetRelationOn I R η := ⟨pred.1,fun x y xy =>
    ⟨le.1.transitive _ ze _ (pred.2 x y xy).1,le.1.transitive _ ze _ (pred.2 x y xy).2⟩⟩
  obtain_dep ⟨σ,e,se,ex,inj⟩ := lx.span_index_l Z hw le ht rp B bx
  have sub := ja_value_mono_l K ea lx lh
  have th := ja_value_trans_l K lh
  have tl := ja_value_trans_l K ll
  have m : Dj_bounded_map_d H L j :=
    ⟨th,tl,fn0_of_function_l k f.inject.1,fun {_ _} dp cp => f.base_l I k src dst th tl dp cp⟩
  have small : Dj_hit_d k ω μ j σ := by
    obtain_dep ⟨U,cu,sm,cover⟩ := g₀.small σ se
    refine ⟨U,cu,sm,?_⟩
    intro x xs y xy
    have xe := le.1.transitive _ se _ xs
    obtain_dep ⟨z,xz⟩ := g₀.toLr_map_d.value_l (g₀.subLevel x (g₀.transLevel η g₀.index x xe))
    exact f.inject.1.1.2 x z y (same x xe z xz) xy ▸ cover x xs z xz
  exact m.span_pocket_l C hw (cs.jensen_l Z hw ob ll) small (sub _ bx)
    (sub _ (ja_value_ordinals_l K le.1 lx σ se)) (sub _ ex) inj

end YesMetaZFC.SetTheory.InnerModel
