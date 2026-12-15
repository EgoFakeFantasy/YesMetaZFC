import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandRepresent

/-! # 原索引的像坐标就是主图在该编号值的像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {G m : M.Domain}

theoremₛ Dj_frame_d.band_entry_l (fr : Dj_frame_d k κ E δ F j)
    {l r} (il : Rd_entry_d i l j) (tr : Rd_entry_d t r j)
    (fg : Rd_entry_d f g j) (it : Rd_entry_d i t f) : Rd_entry_d l r g := by
  let φ : Formula 1 3 := rd_entry0_m .newest (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have test a b c : Formula.satisfies (ρ a b c) φ ↔ Rd_entry_d a b c := rd_entry0_sat_l Z.1 ..
  have abs := fr.delta (p := φ) (rd_entry0_delta_l ..) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ i t f) (ρ l r g) (Fin.cases il (Fin.cases tr (fun _ => fg)))
  exact (test l r g).mp (abs.mp ((test i t f).mpr it))

theoremₛ Dj_real_d.band_point_l (real : Dj_real_d k κ E δ δ F j H G T L)
    (main : Dj_principal_d κ δ H G T L m) {l} (il : Rd_entry_d i l j)
    (ik : M.mem i κ) (ld : M.mem l δ) (fg : M.mem f G)
    (it : Rd_entry_d i t f) (tu : Rd_entry_d t u m) : Dj_realize_d L f l u := by
  obtain_dep ⟨_,g,gg,con,_⟩ := (main.2 _ _).mp tu
  obtain_dep ⟨D,de,read⟩ := real.equal _ _ fg gg
  obtain_dep ⟨B,_,db⟩ := real.inject.1.2.2 D de
  have ii := (read i ik i ik).mpr ⟨t,t,it,con i ik,rfl⟩
  have ll := real.band_entry_l Z il il db ii
  let x : Dj_term_m G δ := ⟨f,l,fg,ld⟩
  let y : Dj_term_m G δ := ⟨g,l,gg,ld⟩
  obtain_dep ⟨v,_,xv⟩ := real.value_l Z x
  have yu : y.value L u := real.const_at_l Z main ld gg con tu
  have eq := (real.eq_l Z (x := x) (y := y) xv yu).mpr ((real.read_l Z ld ld db read).mpr ll)
  exact eq ▸ xv

end YesMetaZFC.SetTheory.InnerModel
