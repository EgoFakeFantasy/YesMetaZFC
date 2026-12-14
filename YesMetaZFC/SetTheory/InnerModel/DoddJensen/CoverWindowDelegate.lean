import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStack

/-! # 固定低标记把所有经由该点的逆像谓词问题递交给上一层 -/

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


theoremₛ Dj_names_d.window_delegate_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (amen : Ra_closed_d P H)
    (q : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G))
    (th : M.mem t H) (ph : M.mem p H)
    (h : Ra_r1_d k ω A β l H θ p α Y V d S) :
    ∃ z, M.mem z Y ∧ ∀ {γ X B c U R j}, M.IsOrdinal γ → Ja_value_d B γ X →
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      (∃ x, Rd_entry_d x z j) → Rd_entry_d B A j →
      ∃ δ F Q b L g, M.IsOrdinal δ ∧ Ja_value_d B δ F ∧ Ra_closed_d Q F ∧
        (∀ x y, Rd_entry_d x y j → Rd_entry_d x y g) ∧ (∃ x, Rd_entry_d x t g) ∧
        M.MemberSubset X F ∧ (∃ x, Rd_entry_d x p g) ∧
        (∀ x y, Rd_entry_d x y g → ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a y G) ∧
        (∀ {ι W}, M.IsOrdinal ι → Ja_value_d B ι W →
          M.mem F W → M.mem Q W → M.mem X W → M.mem U W) ∧
        (Ja_member_d B Q → Ja_member_d B U) ∧
        ∃ sm : Spred_d I b F Q L, Spred_s1map_d I b L l C g sm.1 hi.1 := by
  obtain_dep ⟨u,a,i,s,uh,ah,ih,sh,probe⟩ := h.window_read_l Z hw ob lh hi amen ph
  let w : Fin 6 → High := Fin.cases ⟨t,th⟩ (Fin.cases ⟨u,uh⟩
    (Fin.cases ⟨a,ah⟩ (Fin.cases ⟨i,ih⟩ (Fin.cases ⟨s,sh⟩ (fun _ => ⟨p,ph⟩)))))
  obtain_dep ⟨v,vh,mark⟩ := dj_window_mark_l Z ob lh hi.1.2.1 w
  obtain_dep ⟨z,zy,lift⟩ := r.window_lift_l Z oa ly hw ob lh amen h.initial q vh
  refine ⟨z,zy,?_⟩
  intro γ' X' B' c' U' R' j' og lx sx f pr ba
  obtain_dep ⟨δ',F',Q',b,L',g',od,_,lf,cl,xf,same,hit,image,sm,m⟩ :=
    lift sx f (ja_value_trans_l K lx) pr ba
  have tf := ja_value_trans_l K lf
  have th' := ja_value_trans_l K lh
  have yes := mark (fun y => ∃ x, Rd_entry_d x y g') hit
    (fun h e => m.window_split_l Z sm hi tf th' h e)
  obtain_dep ⟨u',uu⟩ := yes 1
  obtain_dep ⟨a',aa⟩ := yes 2
  obtain_dep ⟨i',ii⟩ := yes 3
  obtain_dep ⟨s',ss⟩ := yes 4
  have test x : M.mem x U' ↔ M.mem x X' ∧ Dj_cut_probe_d k F' Q' x u' a' i' s' := by
    refine ⟨fun xu => ⟨sx.2.1 x xu,?_⟩,fun ⟨xx,ok⟩ => ?_⟩
    · obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (sx.2.1 x xu)
      have yv := ((f.s0_l I).pred_l k sx lo xy).mp xu
      exact (m.probe_l Z sm hi tf th' (same _ _ xy) uu aa ii ss).mpr ((probe y).mp yv).2
    obtain_dep ⟨y,yy,xy⟩ := f.inject.1.2.2 x xx
    exact ((f.s0_l I).pred_l k sx lo xy).mpr ((probe y).mpr ⟨h.initial _ yy,
      (m.probe_l Z sm hi tf th' (same _ _ xy) uu aa ii ss).mp ok⟩)
  have here {ι W} (o : M.IsOrdinal ι) (lw : Ja_value_d B' ι W)
      (fw : M.mem F' W) (qw : M.mem Q' W) (xw : M.mem X' W) : M.mem U' W :=
    dj_window_inside_l Z o lw fw qw xw (m.inject.1.input_mem_of_pairMember uu)
      (m.inject.1.input_mem_of_pairMember aa) (m.inject.1.input_mem_of_pairMember ii)
      (m.inject.1.input_mem_of_pairMember ss) test
  refine ⟨δ',F',Q',b,L',g',od,lf,cl,same,yes 0,xf,yes 5,image,@here,?_,sm,m⟩
  intro hq
  obtain_dep ⟨e,oe,step⟩ := KP.ordinal_successor_l k og
  obtain_dep ⟨T',lt⟩ := ja_value_exists_l K B' e
  have bx : Ja_member_d B' X' := ⟨e,T',oe,lt,ja_value_mem_l K step.predecessor_mem lx lt⟩
  obtain_dep ⟨b',ob',step'⟩ := KP.ordinal_successor_l k od
  obtain_dep ⟨E',le⟩ := ja_value_exists_l K B' b'
  have bf : Ja_member_d B' F' := ⟨b',E',ob',le,ja_value_mem_l K step'.predecessor_mem lf le⟩
  let pack : Fin 3 → M.Domain := Fin.cases F' (Fin.cases Q' (fun _ => X'))
  obtain_dep ⟨ι,W,o,lw,all⟩ :=
    ja_member_finite_l Z pack (Fin.cases bf (Fin.cases hq (fun _ => bx)))
  exact ⟨ι,W,o,lw,here o lw (all 0) (all 1) (all 2)⟩

end YesMetaZFC.SetTheory.InnerModel
