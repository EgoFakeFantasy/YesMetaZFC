import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLocal

/-! # 双谓词选择的最小内码壳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable (sx : Spred_d I c X U R)
local_alias "N" => smdl_structure_l I (R := R) sx.1.2.1
include sx

theoremₛ dj_window_known_first_l {v}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (sub : M.MemberSubset B X) (nb : M.MemberSubset ω B) (px : M.mem p X)
    (vX : M.mem v X) (tag : KPair_d M p A v) :
    Dj_window_known_d k ω c X B p A := by
  let φ : Formula 1 3 := kpair0_m (.bound 2) (.bound 1) .newest
  have hp : φ.IsDelta0 := kpair0_delta_l ..
  have cp : φ.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  let v' : N.Domain := ⟨v,vX⟩
  have q : Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 2)
      (fun z => KPair_d M p (z 1).val (z 0).val) := by
    refine ⟨3,pr_base_m φ,fun i => [.inl 0,.inl 1,.inr none].get i,
      .bounded (.pure hp),pr_base_closed_l φ cp,fun z => ?_⟩
    rw [pr_base_sat_l I k sx tx _ _ hp]
    exact kpair0_sat_l Z.1 ..
  refine dj_window_known_l Z sx hw tx sub nb px (q.exists_l.iff_l ?_)
  intro z
  change (∃ y : N.Domain, KPair_d M p (z 0).val y.val) ↔ _
  exact ⟨fun ⟨_,w⟩ => (kpair_injective_l M w tag).1,fun ex => ⟨v',ex.symm ▸ tag⟩⟩

private theoremₛ dj_window_choice_query_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d U X) (sub : M.MemberSubset B X)
    (cl : Rd_closed_d B) (nb : M.MemberSubset ω B) (px : M.mem p X)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L)
    (ax : M.mem A X) (aw : Dj_window_known_d k ω c X B p A) :
    Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 5)
      (fun z => Ra_sw_val_d k U X L (z 0).val (z 1).val (z 2).val (z 3).val (z 4).val) := by
  let π : Fin 6 → Fin 6 := fun i => ([5,1,2,3,4,0] : List (Fin 6)).get i
  let e (v : Fin 6 → N.Domain) : Env N 6 := ⟨fun i => v (π i),fun _ => ⟨p,px⟩⟩
  have test : Dj_window_syntax_d N (fun y => M.mem y.val B) ⟨p,px⟩ (n := 6)
      (fun z => Formula.satisfies (e z) dj_amen_choice_m) :=
    ⟨6,dj_amen_choice_m,fun i => .inl (π i),
      dj_amen_choice_sigma1_l,dj_amen_choice_closed_l,fun _ => Iff.rfl⟩
  have a := aw.equal_l Z sx hw oa lx amen sub cl nb px ax
  refine (test.plug_l a).iff_l ?_
  intro z
  let w := e (Fin.cases ⟨A,ax⟩ z)
  have aa : (w.bound 5).val = A := rfl
  have see := dj_amen_choice_read_l Z oa lx ob ord sx amen w aa
  exact see

theoremₛ dj_window_known_closed_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d U X) (sub : M.MemberSubset B X)
    (cl : Rd_closed_d B) (nb : M.MemberSubset ω B) (px : M.mem p X)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L)
    (ax : M.mem A X) (aw : Dj_window_known_d k ω c X B p A)
    (h : ∀ x, M.mem x W ↔ M.mem x X ∧ Dj_window_known_d k ω c X B p x) :
    Ra_sw_closed_d k ω U X L W := by
  have wx : M.MemberSubset W X := fun z zw => ((h z).mp zw).1
  have bw : M.MemberSubset B W := fun z zb =>
    (h z).mpr ⟨sub z zb,dj_window_known_arg_l Z sx hw (ja_value_trans_l K lx) sub nb px (.inl zb)⟩
  have cw := dj_window_local_rud_l Z sx hw oa lx amen sub cl nb px h
  refine ⟨wx,?_⟩
  intro u uw a n F r ha i iw b bwe s fs x xh val
  have nat : M.MemberSubset ω W := fun z zw => bw z (nb z zw)
  have aw' := rd_sformula_mem_l Z hw cw nat ha.1
  have iw' := nat i iw
  have sw := rd_finite_seq_mem_l Z hw cw uw bwe fs
  have q := dj_window_choice_query_l Z sx hw oa lx amen sub cl nb px ob ord ax aw
  have use_arg (z : M.Domain) (zw : M.mem z W) :=
    ((h z).mp zw).2.equal_l Z sx hw oa lx amen sub cl nb px (wx z zw)
  have out := (((q.plug_l (use_arg u uw)).plug_l (use_arg a aw')).plug_l
    (use_arg i iw')).plug_l (use_arg s sw)
  refine (h x).mpr ⟨xh,dj_window_known_l Z sx hw (ja_value_trans_l K lx) sub nb px (out.iff_l ?_)⟩
  intro z
  change Ra_sw_val_d k U X L u a i s (z 0).val ↔ _
  exact ⟨fun y => y.unique_l val (ra_order_coherence_l K ob ord).2.1,fun ex => ex.symm ▸ val⟩

end YesMetaZFC.SetTheory.InnerModel
