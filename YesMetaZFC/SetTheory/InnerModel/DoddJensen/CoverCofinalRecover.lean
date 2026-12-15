import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinalCode

/-! # 由任意一枚传递编码标签回收真正的有界集合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


omit Z in
theoremₛ Rj_algebra_d.span_index_l {G : M.Domain → Prop}
    (alg : Rj_algebra_d κ X G) (h : Rj_chart_m X G D) :
    Rj_rel_d X G (fun x y => M.mem x (h.π y)) := by
  apply ((h.old.flip_l alg).comp_l alg h.member).congr_l
  intro x xx y _
  constructor
  · rintro ⟨z,_,eq,mem⟩
    exact eq ▸ mem
  · intro mem
    obtain_dep ⟨z,zx,eq⟩ := h.onto x (h.sub x xx)
    exact ⟨z,zx,eq,eq.symm ▸ mem⟩

theoremₛ Rj_algebra_d.span_recover_l
    (alg : Rj_algebra_d κ X (Dj_span_sync_d k ω q))
    (oe : M.IsOrdinal η) (lx : Ja_value_d R η X)
    (fn : Fn0_d X Y q) (code : Rj_coded_d X (Dj_span_sync_d k ω q) D)
    (ud : M.mem U D) (ax : M.mem A X) (sub : M.MemberSubset U A) :
    M.mem U X := by
  obtain ⟨h⟩ := code.chart_l
  obtain_dep ⟨i,ix,eq⟩ := h.onto U ud
  obtain_dep ⟨P,⟨_,_,run⟩,read⟩ := alg.span_index_l h
  obtain_dep ⟨T,tx,pair⟩ := (ja_value_closed_l K oe lx).1.exists_l k .pair ax ix ax
  obtain_dep ⟨a,xa,ta,tt⟩ := ja_transitive_enclosure_l Z lx tx
  have aa := ta T tt A ((pair A).mpr (.inl rfl))
  have ia := ta T tt i ((pair i).mpr (.inr rfl))
  obtain_dep ⟨b,_,ab⟩ := fn.2.1 a xa
  obtain_dep ⟨W,V,wv,lo,_⟩ := run a b ab
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => W),fun _ => i⟩
  have sat x : φ.denote ρ x ↔ Rd_entry_d x i W := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨u,ux,sep⟩ := ja_separation_l Z oe lx ax φ ρ
    (Fin.cases ix (fun _ => (fn.bound_l wv).1))
  have same : u = U := by
    apply Z.1.eq_of_same_members
    intro x
    have test (xa : M.mem x A) : φ.denote ρ x ↔ M.mem x U := by
      rw [sat,lo x (ta A aa x xa) i ia,read x (alg.trans A ax x xa) i ix]
      exact (congrArg (M.mem x) eq).to_iff
    exact (sep x).trans ⟨fun e => (test e.1).mp e.2,fun e => ⟨sub x e,(test (sub x e)).mpr e⟩⟩
  exact same ▸ ux

end YesMetaZFC.SetTheory.InnerModel
