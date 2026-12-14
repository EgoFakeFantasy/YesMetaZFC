import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbePass
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower

/-! # 共同的活跃缺码迫使比较定向

小模型能读同一缺码时，不能在同步比较后成为严格较小的一方；否则
在另一方分离出探针，再由真迭代保持的低子集反读，违背缺码条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {D X U β z u a i s δ H V : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


theoremₛ Dj_iterable_d.probe_compare_l
    (src : Dj_iterable_d k D X U) (cut : M.MemberSubset U X)
    (dst : Dj_iterable_d k δ H V) (bd : M.mem β D) (bδ : M.mem β δ)
    (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (probe : ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s)
    (miss : ¬ M.mem z H) :
    ∀ ⦃r W⦄, (M.mem r D ∨ r = D) → (M.mem r δ ∨ r = δ) →
      V_d I r W → ∀ ⦃x⦄, M.mem x W → M.mem x H → M.mem x X := by
  obtain_dep ⟨θ,Y,B,P,R,_,_,lt,rt,cmp⟩ := dj_compare_l Z (src.stage_l Z).ordinal src dst
  have sub : M.MemberSubset P Y := by
    rcases cmp with ini | ⟨_,_,_,_,le,p,y,_⟩
    · have keep := ini
      obtain ⟨l,r,ol,orr,lr,y,p,_⟩ := ini
      rcases KP.ordinal_trichotomy_l k ol orr with rfl | h | h
      · exact fun x hx => (ja_value_unique_l K p y) ▸ hx
      · obtain_dep ⟨u',a',i',s',by',uy,ay,iy,sy,new⟩ :=
          lt.probe_pass_l Z cut bd ux ax ix sx probe
        have zp := keep.probe_mem_l Z (ja_value_mem_l K h y p) by' uy ay iy sy new
        have low : M.MemberSubset z δ := fun x xz =>
          (dst.stage_l Z).ordinal.transitive β bδ x ((probe x).mp xz).1
        exact (miss ((rt.subsets_l Z low).mpr zp)).elim
      · exact (KP.mem_irrefl_d k r (lr r h)).elim
    · exact ja_value_mono_l K le p y
  intro r W rd rδ rank x xw xh
  exact (lt.low_rank_l Z rd rank x xw).mpr (sub x ((rt.low_rank_l Z rδ rank x xw).mp xh))

end YesMetaZFC.SetTheory.InnerModel
