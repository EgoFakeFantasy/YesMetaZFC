import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandNoDrop

/-! # 逐库存的精确内部良基判据 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


include C

theoremₛ dj_band_raw_iff_l (hw : M.IsOmega ω) :
    (∃ Y X, Dj_ext_raw_d k κ δ j G Y X) ↔ ¬ Dj_band_drop_d ω κ j δ G := by
  constructor
  · rintro ⟨Y,X,raw⟩
    exact raw.band_no_drop_l C hw
  intro no
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, edge := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using I
  have wf : Wf_rel_d B R := by
    apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
    intro S seq drop
    exact no (dj_band_rows_drop_l C prod edge seq drop)
  obtain_dep ⟨T,V,col⟩ := wc_map_exists_l Z wf
  exact ⟨T,V,B,R,prod,edge,col⟩

/-- 供原始有序对测试直接调用。两列是同一模型中的实际集合函数；
没有代表在 K 的附加假设。 -/
theoremₛ dj_band_raw_chain_l (hw : M.IsOmega ω)
    (wf : ∀ S T, Fn0_d ω G S → Fn0_d ω δ T →
      (∀ n, M.mem n ω → ∀ l, M.SuccessorOf l n → ∀ f g i t,
        Rd_entry_d n f S → Rd_entry_d l g S → Rd_entry_d n i T → Rd_entry_d l t T →
        Dj_two_d κ j t i (Dj_apply_d g f M.mem)) → False) :
    ∃ Y X, Dj_ext_raw_d k κ δ j G Y X := by
  refine (dj_band_raw_iff_l C hw).mpr ?_
  rintro ⟨S,T,seq,idx,bad⟩
  exact wf S T seq idx bad

end YesMetaZFC.SetTheory.InnerModel
