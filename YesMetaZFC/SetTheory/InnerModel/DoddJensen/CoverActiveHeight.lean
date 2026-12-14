import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveIndex

/-! # 活跃图把最高源序数送到 K 的真实后继

将编号界与临界点分开。下界只由旧图共尾性与源窗口不含 η 得到。
上界用 Π₂ 图在目标层中给出整张单射；只把值域和成员关系回收至 K。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t m H : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_table_push_d.active_height_l {a b : Core.Domain} {F L r}
    {src : Spred_d I c H U R} {dst : Spred_d I d T W S}
    (push : Dj_table_push_d k src dst m) (s : Dj_bounded_map_d H T m)
    (level : Ra_level_d W T) (next : Core.IsHartogsNumber J b a)
    (oa : M.IsOrdinal a.val) (ob : M.IsOrdinal b.val)
    (low : ∀ x, M.mem x T → Ra_bounded_d a.val x → Dj_core_d k ω x)
    (co : Ra_cofinal_d F r) (all : M.MemberSubset b.val F)
    (dom : Fn0_d L F r) (tr : M.TransitiveSet L) (out : ¬ M.mem η L)
    (same : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m)
    (oe : M.IsOrdinal η) (eh : M.mem η H)
    (move : Rd_entry_d ν a.val m)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ ν) :
    Rd_entry_d η b.val m := by
  obtain_dep ⟨μ,mt,em⟩ := s.graph.2.1 η eh
  have om := s.ordinal_l Z em oe
  rcases KP.ordinal_trichotomy_l k om ob with eq | lt | gt
  · exact eq ▸ em
  · obtain_dep ⟨x,y,xy,my⟩ := co μ (all μ lt)
    exact (out (tr x (dom.bound_l xy).1 η ((s.member_l em (same x y xy)).mpr my))).elim
  · obtain_dep ⟨f,ft,inj⟩ := push.index_transfer_l Z s em move num b.val gt
    obtain_dep ⟨i,oi,li⟩ := level
    have small := dj_active_number_l Z hw oi li oa low ob.transitive (s.target μ mt b.val gt) ft inj
    exact (KP.mem_irrefl_d l b ((next.2 b next.1).mpr (dj_small_core_l Z hw small))).elim


end YesMetaZFC.SetTheory.InnerModel
