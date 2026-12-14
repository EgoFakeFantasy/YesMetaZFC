import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates

/-! # 同次最早无覆盖窗的真实小基逃逸

令下层谓词来自已经支持主码拉回的归约态。先取一个同时高过
被测缺码与编号域的严格初段，由原壳的小初段覆盖把其像与一枚
参数并入同一 K 集；大窗无覆盖迫使拉回的基谓词严格变短。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


theoremₛ Dj_lift_d.window_escape_l {b m ζ Z' B' l N e P}
    (g : Dj_lift_d k ω μ δ κ τ η B' j Z' Φ)
    (inf : M.IsInfiniteCardinal I ω μ)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (cb : Dj_core_d k ω B) (cv : Dj_core_d k ω V)
    (src : Spred_d I l X A N) (dst : Spred_d I e Y B P)
    (base : Spred_s0map_d I l N e P m src.1 dst.1)
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (f : Spred_s0map_d I c R d S m sx.1 sy.1)
    (amen : Ra_closed_d U X) (ax : M.mem A X) (ex : M.mem η X)
    (lim : M.IsLimitOrdinal η) (le : Dj_window_domain_d A η E)
    (rel : M.IsSetRelationOn I A η) (ze : M.mem ζ η) (inc : M.MemberSubset E X)
    (num : ∀ x, M.mem x E → ∃ e, M.mem e E ∧ M.IsSetInjectionFromTo I e x ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω c X β D) (miss : ¬ M.mem D E)
    (lock : Dj_window_locked_d k ω A X U)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m) :
    ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q D ∧
      Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  have bound : ∃ t, M.mem t η ∧ (M.mem ζ t ∨ ζ = t) ∧ (M.mem β t ∨ β = t) := by
    rcases lim.1.compare_eq_l Z.1 ze be with e | h | h
    · exact ⟨ζ,ze,.inr rfl,.inr e.symm⟩
    · exact ⟨β,be,.inl h,.inr rfl⟩
    · exact ⟨ζ,ze,.inr rfl,.inl h⟩
  obtain_dep ⟨t,te,zt,bt⟩ := bound
  obtain_dep ⟨σ,_,step⟩ := KP.ordinal_successor_l k (lim.1.mem te)
  have se := oc_succ_in_lim_l k lim te step
  have zs := (step ζ).mpr (zt.elim Or.inl fun h => .inr (fun x => Iff.of_eq (congrArg (M.mem x) h)))
  have bs := (step β).mpr (bt.elim Or.inl fun h => .inr (fun x => Iff.of_eq (congrArg (M.mem x) h)))
  rcases lock.window_full_l Z hw oa lx sx amen ax ex lim.1 le rel se zs bs inc
      num query miss ax with ⟨p,G,r,L,H,px,seed,orr,order,hull,reach,_⟩ | escape
  · have early x (xs : M.mem x σ) y (xy : Rd_entry_d x y m) : Rd_entry_d x y j := by
      have xe := g.height.transitive σ se x xs
      obtain_dep ⟨z,xz⟩ := g.toLr_map_d.value_l (g.subLevel x (g.transLevel η g.index x xe))
      exact f.inject.1.1.2 x z y (same x xe z xz) xy ▸ xz
    obtain_dep ⟨T,ct,sub,sm,cover⟩ := (g.small σ se).window_seed_l C hw inf
      (cb.jensen_l Z hw ob ly) f.inject.1 early px seed
    obtain_dep ⟨W,cw,wm,_,all⟩ := hull.window_envelope_l C hw inf cb cv oa lx ob ly
      orr order src dst base sx sy f amen reach ct sub sm cover
    exact (g.large ⟨W,cw,wm,fun x xe y xy => all x xe y (same x xe y xy)⟩).elim
  exact escape


end YesMetaZFC.SetTheory.InnerModel
