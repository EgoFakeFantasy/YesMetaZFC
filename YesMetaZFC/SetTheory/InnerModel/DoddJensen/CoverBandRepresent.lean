import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandCompose

/-! # 使外部编号与真层中的逆表复合成为同一个混合代表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P : M.Domain}

theoremₛ Dj_band_pool_d.band_represent_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lh : Ja_value_d A α H) (src : Spred_d I c H P R) (amen : Ra_closed_d P H)
    (ah : M.mem A H) (pool : Dj_band_pool_d k ω κ η c H E G)
    (se : M.mem s η) (sh : M.MemberSubset s H) (pe : M.mem p E) (fp : Fn0_d κ s p)
    (dh : M.MemberSubset D H) (qh : M.mem q H) (fq : Fn0_d s D q)
    (co : Cp0_d κ s D p q f) : M.mem f G := by
  obtain_dep ⟨U,sp⟩ := dj_sigma_pool_l Z (ω := ω) (κ := s) (c := c) (X := H)
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have d : φ.IsDelta0 := rd_entry0_delta_l ..
  have cφ : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Fin 3 → Fin 2 ⊕ {v // M.mem v H} :=
    Fin.cases (.inl 1) (Fin.cases (.inl 0) (fun _ => .inr ⟨q,qh⟩))
  obtain_dep ⟨g,gu,res⟩ := sp.amen_witness_l Z hw oa lh src amen ah sh
    (P := fun i a => Rd_entry_d i.val a.val q)
    (((dj_amen_pure_l Z lh src d cφ).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..) (by
      intro i is
      obtain_dep ⟨y,yd,iy⟩ := fq.2.1 i.val is
      exact ⟨⟨y,dh _ yd⟩,iy⟩)
  obtain ⟨fg,rep⟩ := (sp g).mp gu
  have fh : Fn0_d κ H f := co.1.retarget_l (fun _ _ ix => dh _ (co.1.bound_l ix).2)
  refine (pool f).mpr ⟨fh,s,se,p,pe,g,fp,fg,rep,fh,fun i ik => ?_⟩
  obtain_dep ⟨l,ls,y,yd,il,ly,iy⟩ := co.2 i ik
  obtain_dep ⟨z,zh,lz⟩ := fg.2.1 l ls
  have eq := (fn0_function_l k fq).1.2 l z y (res ⟨l,sh l ls⟩ ⟨z,zh⟩ lz) ly
  exact ⟨l,ls,y,dh y yd,il,eq ▸ lz,iy⟩

end YesMetaZFC.SetTheory.InnerModel
