import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowColumns

/-! # 一个低层标记同时约束三项全局性质和一个任意的高参数 -/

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


theoremₛ Dj_names_d.window_receiver_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d B β H)
    (amen : Ra_closed_d P H) (yh : M.MemberSubset Y H)
    (q : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G))
    (th : M.mem t H) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      ∃ W m L, M.MemberSubset W H ∧ M.mem t W ∧
        (∀ z, M.mem z Y → (M.mem z W ↔ ∃ x, Rd_entry_d x z j)) ∧
        (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) ∧
        ∃ sub : Ssub_d I l m H C W L, Spred_s1sub_d I sub := by
  obtain_dep ⟨a,ad,at'⟩ := r.onto _ th
  obtain_dep ⟨b,by',here⟩ := r.window_here_l Z oa ly yh q
  obtain_dep ⟨c,cy,rud⟩ := r.window_rud_l Z oa ly (ja_value_trans_l K lh)
    (ja_value_closed_l K ob lh).1
  obtain_dep ⟨v,vy,wit⟩ := r.window_columns_l Z oa ly hw ob lh amen
  let w : Fin 4 → Low := Fin.cases ⟨a,r.sub _ ad⟩
    (Fin.cases ⟨b,by'⟩ (Fin.cases ⟨c,cy⟩ (fun _ => ⟨v,vy⟩)))
  obtain_dep ⟨p,py,mark⟩ := dj_window_mark_l Z oa ly lo.1.2.1 w
  refine ⟨p,py,?_⟩
  intro l' X' U' R' j' sx f tx pr
  have ok := mark (fun z => ∃ x, Rd_entry_d x z j') pr
    (fun h e => f.window_split_l Z sx lo tx (ja_value_trans_l K ly) h e)
  obtain_dep ⟨W,wh,image⟩ := r.window_join_l Z j'
  have tw := (image _).mpr ⟨a,ok 0,at'⟩
  have cl := rud sx f tx (ok 2) image
  obtain_dep ⟨m,L,sub⟩ := smdl_substructure_l I Z hi.1 wh ⟨t,tw⟩
  exact ⟨W,m,L,wh,tw,here sx f tx (ok 1) image,image,sub,
    spred_s1sub_of_witness_l k hi sub (fun hp cp =>
      wit sx f tx (ok 3) image wh cl t tw hp cp)⟩

end YesMetaZFC.SetTheory.InnerModel
