import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanAvoid

/-! # 共尾小窗不能以其中一个元素穷尽高层的唯一读名 -/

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



theoremₛ Dj_bounded_map_d.span_short_l {t : Core.Domain} (h : Dj_bounded_map_d X Y q)
    (reg : Core.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (part : Dj_region_d k ω t.val F) (cs : Dj_core_d k ω S)
    (rel : M.IsSetRelationOn I S t.val) (ly : Ja_value_d S t.val Y)
    (co : Ra_cofinal_d Y q)
    (m : Dj_bounded_map_d H L j)
    (cl : Rd_closed_d L) (cq : Dj_core_d k ω Q) (ct : Dj_core_d k ω L)
    (same : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (f : Spred_s1map_d I c V d W j src.1 dst.1)
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ph : M.mem p H) (bx : M.mem B X)
    (names : ∀ x, M.mem x H → ∃ t, M.mem t B ∧
      ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ φ ↔ (ξ.bound 0).val = x)) : False := by
  obtain_dep ⟨A,ay,ba⟩ := h.graph.2.1 B bx
  obtain_dep ⟨p',pl,pp⟩ := m.graph.2.1 p ph
  let ν : Env N₂ 1 := ⟨fun _ => ⟨p',pl⟩,fun _ => ⟨p',pl⟩⟩
  obtain_dep ⟨G,cg,read⟩ := dj_span_image_l Z dst hw m.target cl cq ct hp cp ν
  apply dj_span_trap_l C hw h reg wt part cs rel ly co ay cg
  intro x y xy
  obtain ⟨xh,yl⟩ := m.graph.bound_l (same x y xy)
  obtain_dep ⟨s,sb,test⟩ := names x xh
  obtain_dep ⟨u,_,su⟩ := h.graph.2.1 s (h.source _ bx _ sb)
  obtain ⟨sh,ul⟩ := m.graph.bound_l (same s u su)
  have spec (z : N₂.Domain) : Rd_entry_d u z.val G ↔ z.val = y :=
    (read ⟨u,ul⟩ z).trans (dj_span_avoid_l Z src dst m.source m.target f hp cp
      ⟨p,ph⟩ ⟨s,sh⟩ ⟨x,xh⟩ ⟨p',pl⟩ ⟨u,ul⟩ ⟨y,yl⟩ pp (same s u su) (same x y xy) test z)
  refine ⟨u,(h.member_l su ba).mp sb,(spec ⟨y,yl⟩).mpr rfl,?_⟩
  intro z zy uz
  obtain_dep ⟨w,w',ww,zw⟩ := co z zy
  exact (spec ⟨z,m.target _ (m.graph.bound_l (same w w' ww)).2 _ zw⟩).mp uz

end YesMetaZFC.SetTheory.InnerModel
