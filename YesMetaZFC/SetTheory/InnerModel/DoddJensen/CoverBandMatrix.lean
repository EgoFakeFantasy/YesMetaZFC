import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandSquare

/-! # 由投影和同输入真值取得任意两行的二元矩阵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G P : M.Domain} {src : Spred_d I c H P R}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

theoremₛ Dj_band_pool_d.band_matrix_l (pool : Dj_band_pool_d k ω κ η c H E G)
    (fr : Dj_frame_d k κ E δ F j) (tr : M.TransitiveSet H)
    (project : Dj_projectable_d κ E H G) (test : Dj_table_trace_d k src κ E G)
    (pe : M.mem p E) (qe : M.mem q E) (fp : Fn0_d κ κ p) (fq : Fn0_d κ κ q)
    (onto : ∀ i, M.mem i κ → ∀ l, M.mem l κ →
      ∃ t, M.mem t κ ∧ Rd_entry_d t i p ∧ Rd_entry_d t l q)
    (fg : M.mem f G) (gg : M.mem g G) {W : M.Domain → M.Domain → Prop}
    {φ : Formula 1 2} (d : φ.IsDelta0) (cp : φ.FreeClosed)
    (law : ∀ ρ : Env M 2, Formula.satisfies ρ φ ↔ W (ρ.bound 0) (ρ.bound 1)) :
    Dj_matrix_in_d κ E (Dj_apply_d f g W) := by
  obtain_dep ⟨u,ug,cu⟩ := project p f pe fp fg
  obtain_dep ⟨v,vg,cv⟩ := project q g qe fq gg
  have ff := ((pool _).mp fg).1
  have fv := ((pool _).mp gg).1
  let h : Fin 2 → M.Domain := Fin.cases u (fun _ => v)
  have hg : ∀ i, M.mem (h i) G := Fin.cases ug (fun _ => vg)
  obtain_dep ⟨J,je,jk,read⟩ := test h hg (.bounded (.pure d)) (pr_base_closed_l _ cp)
  obtain_dep ⟨D,de,graph⟩ := fr.band_square_l Z pe qe je
  refine ⟨D,de,fun i ik l lk => (graph i ik l lk).trans ?_⟩
  obtain_dep ⟨x,xh,ix⟩ := ff.2.1 i ik
  obtain_dep ⟨y,yh,ly⟩ := fv.2.1 l lk
  let ρ : Env N 2 := ⟨Fin.cases ⟨x,xh⟩ (fun _ => ⟨y,yh⟩),fun _ => ⟨x,xh⟩⟩
  have agrees t (tk : M.mem t κ) (ti : Rd_entry_d t i p) (tl : Rd_entry_d t l q) :
      M.mem t J ↔ Dj_apply_d f g W i l := by
    rw [read t tk ρ (Fin.cases ((cu.value_l fp ff ti).mpr ix)
      (fun _ => (cv.value_l fq fv tl).mpr ly)),pr_base_sat_l I k src tr _ _ d,
      law,dj_apply_iff_l ff fv ix ly W]
    rfl
  constructor
  · rintro ⟨t,tj,ti,tl⟩
    exact (agrees t (jk t tj) ti tl).mp tj
  · intro h
    obtain_dep ⟨t,tk,ti,tl⟩ := onto i ik l lk
    exact ⟨t,(agrees t tk ti tl).mpr h,ti,tl⟩

end YesMetaZFC.SetTheory.InnerModel
