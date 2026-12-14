import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowTest

/-! # 实际低壳的像通过模型内的全部有限码检验 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (sy : Spred_d I d Y V S)
local_alias "N" => smdl_structure_l I (R := S) sy.1.2.1

theoremₛ Spred_s1map_d.window_range_closed_l
    (sx : Spred_d I c X U R) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (ty : M.TransitiveSet Y) (cl : Rd_closed_d Y) (sub : M.MemberSubset W Y)
    (read : ∀ y, M.mem y W ↔ ∃ x, Rd_entry_d x y j) : Rd_closed_d W := by
  intro e a b v aw bw vw z out
  let φ : Formula 1 4 := rd_graph_m e (.bound 1) (.bound 2) (.bound 3) .newest
  have hp : φ.IsDelta0 := rd_graph_delta_l ..
  have cp : φ.FreeClosed := rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl
  let ρ : Env N 3 := ⟨Fin.cases ⟨a,sub _ aw⟩
    (Fin.cases ⟨b,sub _ bw⟩ (fun _ => ⟨v,sub _ vw⟩)),fun _ => ⟨a,sub _ aw⟩⟩
  have hit : ∀ i, ∃ t, Rd_entry_d t (ρ.bound i).val j :=
    Fin.cases ((read _).mp aw) (Fin.cases ((read _).mp bw) (fun _ => (read _).mp vw))
  have law (x : N.Domain) : Formula.satisfies (ρ.push x) (pr_base_m φ) ↔
      Rd_fun_d e a b v x.val :=
    (pr_base_sat_l I k sy ty _ _ hp).trans (rd_graph_sat_l k ..)
  have hy := cl e a b v (sub _ aw) (sub _ bw) (sub _ vw) z out
  obtain ⟨x,xr,yes⟩ := f.window_exists_l Z sx sy (.bounded (.pure hp))
    (pr_base_closed_l φ cp) ρ hit ⟨⟨z,hy⟩,(law _).mpr out⟩
  exact rd_fun_unique_l Z.1 ((law x).mp yes) out ▸ (read _).mpr xr

theoremₛ Spred_s1map_d.window_range_test_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (sx : Spred_d I c X U R) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (amen : Ra_closed_d V Y)
    (read : ∀ y, M.mem y W ↔ ∃ x, Rd_entry_d x y j) :
    Dj_window_test_d k ω d Y W := by
  have sub : M.MemberSubset W Y := fun y yw =>
    ((read _).mp yw).elim fun _ e => f.inject.1.output_mem_of_pairMember e
  have cl := f.window_range_closed_l Z sy sx (ja_value_trans_l K ly)
    (ja_value_closed_l K ob ly).1 sub read
  refine ⟨sub,?_⟩
  intro u uw a m F r ha i iw b bw s fs ex
  have nt := dj_window_numbers_l Z hw cl uw
  have aw := rd_sformula_mem_l Z hw cl nt ha.1
  have sw := rd_finite_seq_mem_l Z hw cl uw bw fs
  let ρ : Env N 4 := ⟨Fin.cases ⟨u,sub _ uw⟩ (Fin.cases ⟨a,sub _ aw⟩
    (Fin.cases ⟨i,sub _ (nt i iw)⟩ (fun _ => ⟨s,sub _ sw⟩))),fun _ => ⟨u,sub _ uw⟩⟩
  have hit : ∀ h, ∃ x, Rd_entry_d x (ρ.bound h).val j :=
    Fin.cases ((read _).mp uw) (Fin.cases ((read _).mp aw)
      (Fin.cases ((read _).mp (nt i iw)) (fun _ => (read _).mp sw)))
  have law (x : N.Domain) : Formula.satisfies (ρ.push x) pr_swt_m ↔
      Ssk_wit_d I ω d Y u a i s x.val :=
    dj_amen_read_l Z (n := m) (F := F) (r := r) hw ob ly sy amen (ρ.push x) ha iw
  obtain_dep ⟨x,xy,good⟩ := ex
  obtain ⟨y,yr,yes⟩ := f.window_exists_l Z sx sy pr_swt_sigma1_l pr_swt_closed_l ρ hit
    ⟨⟨x,xy⟩,(law _).mpr good⟩
  exact ⟨y.val,(read _).mpr yr,(law _).mp yes⟩

end YesMetaZFC.SetTheory.InnerModel
