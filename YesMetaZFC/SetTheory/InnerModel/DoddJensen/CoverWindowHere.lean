import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowAccess

/-! # 收回名字像与低层的全部交，不把谓词当作域内元素。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P G l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
  {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "Low" => {z // M.mem z Y}
local_alias "High" => {z // M.mem z H}

include oa ly r


theoremₛ Dj_names_d.window_here_l
    (yh : M.MemberSubset Y H)
    (q : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G)) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j W},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) →
      ∀ z, M.mem z Y → (M.mem z W ↔ ∃ x, Rd_entry_d x z j) := by
  have rev : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 1).val (x 0).val G) :=
    q.rename_l (Fin.cases (1 : Fin 2) (fun _ => 0))
  obtain_dep ⟨p,py,mark⟩ := dj_window_pass_l Z oa ly lo q
  obtain_dep ⟨u,uy,back⟩ := dj_window_pass_l Z oa ly lo rev
  obtain_dep ⟨w,tag⟩ := I.total p u
  have wy := (ja_value_closed_l K oa ly).1 .opair _ _ _
    py uy uy w (rd_opair_value_l Z.1 tag)
  refine ⟨w,wy,?_⟩
  intro c' X' U' R' j' W' sx f tx wr image z zy
  obtain ⟨pr,ur⟩ := f.window_split_l Z sx lo tx (ja_value_trans_l K ly) wr tag
  constructor
  · intro zw
    obtain_dep ⟨a,ar,az⟩ := (image _).mp zw
    obtain ⟨ad,zh⟩ := r.fn.bound_l az
    obtain ⟨x,xr,ax⟩ := back sx f tx ur (fun _ => ⟨a,r.sub _ ad⟩) (fun _ => ar)
      ⟨⟨z,zy⟩,az⟩
    have e := r.fn.2.2 a ad z zh x.val (yh _ x.property) az ax
    rw [e]
    exact xr
  · intro zr
    obtain_dep ⟨a,ad,az⟩ := r.onto z (yh _ zy)
    obtain ⟨x,xr,xz⟩ := mark sx f tx pr (fun _ => ⟨z,zy⟩) (fun _ => zr)
      ⟨⟨a,r.sub _ ad⟩,az⟩
    exact (image _).mpr ⟨x.val,xr,xz⟩

end YesMetaZFC.SetTheory.InnerModel
