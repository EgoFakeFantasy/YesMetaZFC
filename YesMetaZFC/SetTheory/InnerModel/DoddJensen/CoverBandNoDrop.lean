import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandSequence

/-! # 已有的坍塌禁止同一库存的任意内部降链 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


include C

theoremₛ Dj_ext_raw_d.band_no_drop_l (hw : M.IsOmega ω)
    (raw : Dj_ext_raw_d k κ δ j G Y X) : ¬ Dj_band_drop_d ω κ j δ G := by
  rintro ⟨F,T,fn,tn,step⟩
  obtain_dep ⟨B,R,prod,edge,col⟩ := raw
  obtainₛ H, cut := ⟪x ∈ B | ∃ n ∈ ω, ∃ f ∈ G, ∃ ξ ∈ δ,
    rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(n,ξ,T) ∧ kpair0_sat_l(x,f,ξ)⟫
  have term n (nw : M.mem n ω) : ∃ p f ξ, M.mem p H ∧
      Rd_entry_d n f F ∧ Rd_entry_d n ξ T ∧ KPair_d M p f ξ := by
    obtain_dep ⟨f,fg,nf⟩ := fn.2.1 n nw
    obtain_dep ⟨ξ,xd,nx⟩ := tn.2.1 n nw
    obtain_dep ⟨p,tag⟩ := I.total f ξ
    exact ⟨p,f,ξ,(cut p).mpr ⟨(prod p).mpr ⟨f,fg,ξ,xd,tag⟩,
      n,nw,f,fg,ξ,xd,nf,nx,tag⟩,nf,nx,tag⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨p,_,_,ph,_⟩ := term o ow
  obtain_dep ⟨x,xh,least⟩ := col.well_founded_l k H
    (fun y yh => ((cut y).mp yh).1) ⟨p,ph⟩
  obtain_dep ⟨xb,n,nw,f,_,ξ,_,nf,nx,tag⟩ := (cut x).mp xh
  obtain_dep ⟨m,mn,mw⟩ := hw.1.2 n nw
  obtain_dep ⟨y,g,η,yh,mg,my,tag'⟩ := term m mw
  obtain_dep ⟨E,S,es,ex,low⟩ := step n nw m mn f g ξ η nf mg nx my
  exact least y yh ((edge y x).mpr
    ⟨((cut y).mp yh).1,xb,g,η,f,ξ,E,S,tag',tag,es,ex,low⟩)

end YesMetaZFC.SetTheory.InnerModel
