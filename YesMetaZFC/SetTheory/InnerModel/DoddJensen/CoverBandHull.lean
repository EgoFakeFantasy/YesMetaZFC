import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandTail

/-! # 不要求谓词统一有界的后继层生成 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

/-- 取前层的真实序数高度作固定支撑。有序对若出现在后继层，
其两坐标均在已固定的内部序数尾内；不要求整个 A 在较低坐标处截止。 -/
theoremₛ Ja_value_d.band_generated_l {b}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (bd : M.SuccessorOf d b)
    (lb : Ja_value_d A b B) (od : M.IsOrdinal d) (ld : Ja_value_d A d D)
    (os : M.IsOrdinal s) (hs : Ra_height_d s B) (sd : M.mem s D)
    (pred : ∀ x, M.mem x A → ∃ i l, M.IsOrdinal i ∧ M.IsOrdinal l ∧ KPair_d M x i l) :
    ∃ r, M.SuccessorOf r s ∧ Ra_generated_d k ω A D r s := by
  obtain_dep ⟨v,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω od
  obtain_dep ⟨s',mul',add⟩ := (ZF.ordinalMultiplication_successor_iff Z I (hw.isOrdinal k) ob bd).mp mul
  have eq : s' = s := Z.1.eq_of_same_members _ _ fun i =>
    (ja_height_l Z hw ob mul' lb i).trans (hs i).symm
  subst s'
  obtain_dep ⟨r,orr,sr⟩ := KP.ordinal_successor_l k os
  have seed x : M.mem x r ↔ M.mem x s ∨ x = s :=
    (sr x).trans (or_congr Iff.rfl ⟨Z.1.eq_of_same_members x s, fun e => e ▸ fun _ => Iff.rfl⟩)
  have td := ja_value_trans_l K ld
  have sub : M.MemberSubset r D := fun x hx =>
    ((seed x).mp hx).elim (td s sd x) (fun e => e.symm ▸ sd)
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A D
  obtain_dep ⟨c,R,src⟩ := spred_exists_l I Z ⟨s,sd⟩ (fun x hx => (cut.1 x hx).1)
  obtain_dep ⟨H,C,Q,j,β,core⟩ := ra_c1_exists_l Z hw od
    (ja_value_trace_l K od ld cut) src orr.transitive sub sd
  obtain_dep ⟨e,N,c',R',dst,src',f⟩ := core.embedding
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 src src'
  obtain ⟨oβ,lc,bd'⟩ := core.level
  have g := f.s0_l I
  have ss := core.fixed s sr.predecessor_mem
  have tc := ja_value_trans_l K lc
  have cl := (ja_value_closed_l K oβ lc).1
  have fix := g.band_tail_l Z hw dst src tc td cl add ss
    (fun x hx => core.fixed x ((seed x).mpr (.inl hx)))
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l K Q d
  have pair {V x} (tr : M.TransitiveSet V) (bnd : ∀ t, M.mem t V → M.IsOrdinal t → M.mem t v)
      (xv : M.mem x V) (xa : M.mem x A) : Rd_entry_d x x j := by
    obtain_dep ⟨i,l,oi,ol,tag⟩ := pred x xa
    obtain_dep ⟨u,ux,iu⟩ := (kpair_union_l M tag i).mpr (.inl rfl)
    obtain_dep ⟨w,wx,lw'⟩ := (kpair_union_l M tag l).mpr (.inr rfl)
    exact g.low_pair_l Z dst src tc td fix cl (bnd i (tr u (tr x xv u ux) i iu) oi)
      (bnd l (tr w (tr x xv w wx) l lw') ol) tag
  have agree x (xc : M.mem x C) : M.mem x Q ↔ M.mem x A := by
    obtain_dep ⟨y,yd,xy⟩ := g.inject.1.2.2 x xc
    have read := (g.pred_l k dst src xy).trans
      ((ra_cut_iff_l.mp cut y).trans (and_iff_right yd))
    refine read.trans ⟨fun ya => ?_,fun xa => ?_⟩
    · have yy := pair td (fun t h o => (ja_height_l Z hw od mul ld t).mpr ⟨h,o⟩) yd ya
      exact (g.inject.2 x y y xy yy).symm ▸ ya
    · have xx := pair tc (fun t h o => (ja_height_l Z hw od mul lw t).mpr
        ⟨ja_value_mono_l K bd' lc lw t h,o⟩) xc xa
      exact g.inject.1.1.2 x x y xx xy ▸ xa
  have levC := ja_value_congr_l K oβ lc agree
  have cb : Ra_cut_d A C Q := ⟨fun x xq => ⟨dst.2.1 x xq,(agree x (dst.2.1 x xq)).mp xq⟩,
    fun x xc => (agree x xc).mpr⟩
  have sc := g.inject.1.input_mem_of_pairMember ss
  have fresh : ¬ M.mem s B := fun h => KP.mem_irrefl_d k s ((hs s).mpr ⟨h,os⟩)
  have lt : M.mem b β := by
    rcases KP.ordinal_trichotomy_l k oβ ob with e | h | h
    · exact (fresh (ja_value_unique_l K (e ▸ levC) lb ▸ sc)).elim
    · exact (fresh (ja_value_mono_l K (ob.transitive β h) levC lb s sc)).elim
    · exact h
  have same := Z.1.eq_of_same_members β d fun i => Iff.intro (bd' i) (fun h =>
    ((bd i).mp h).elim (oβ.transitive b lt i) (fun e => (Z.1.eq_of_same_members i b e).symm ▸ lt))
  subst β
  obtain rfl := ja_value_unique_l K ld levC
  obtain_dep ⟨u,_,_,γ,L,T,_,_,us,inc,oγ,ord,gen⟩ := core.generated_l Z hw od
    (ja_value_trace_l K od ld cut) src
  have eq : u = s := g.inject.2 u s s us ss
  subst u
  exact ⟨r,sr,Q,γ,L,T,cb,oγ,ord,inc,gen⟩

end YesMetaZFC.SetTheory.InnerModel
