import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowTable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveLanding

/-! # 每一份合规库存都得到同一大基谓词的真实像

不预设目标层在 K，也不预设名表的像。先取未知基底的目标层，
用长幂代表回读短码，再靠编号的 Π₂ 推送确定 η 的像；最后才读大关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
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


theoremₛ Dj_color_table_d.window_predicate_l {a b : Core.Domain} {m r G}
    {src : Spred_d I c H U X}
    (tab : Dj_color_table_d k ω κ R E a.val F r src G T W m)
    (lim : M.IsLimitOrdinal κ) (la : M.IsLimitOrdinal a.val)
    (ob : M.IsOrdinal b.val) (next : Core.IsHartogsNumber J b a)
    (h : Lr_map_d k ω B j Φ) (link : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y j)
    (image : Rd_entry_d η b.val j) (rel : M.IsSetRelationOn I R η)
    (rs : Rd_entry_d R S j) (oe : M.IsOrdinal η) (ll : Ja_value_d R η E)
    (out : ¬ M.mem η E) (all : M.MemberSubset b.val F)
    (target : Dj_host_d a.val F) (cf : Dj_core_d k ω F)
    (co : Ra_cofinal_d F r)
    (oa : M.IsOrdinal α) (lh : Ja_value_d R α H) (kh : M.mem κ H)
    (rh : M.mem R H) (eh : M.mem η H)
    (low : ∀ x, M.mem x H → Ra_bounded_d κ x → M.mem x E)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ κ)
    (extend : Dj_bounded_map_d H T m →
      (∀ u v, M.mem u H → Ra_bounded_d κ u → Rd_entry_d u v r → Rd_entry_d u v m) →
      ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m) :
    Rd_entry_d R S m ∧ Rd_entry_d η b.val m ∧ Ra_level_d S T ∧
      (∀ u, M.mem u T → Ra_bounded_d a.val u → M.mem u F) ∧
      ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m := by
  obtain_dep ⟨S',s,fr,rs',agree,lt,d₀,N,base,d₁,V,dst,_,push⟩ :=
    tab.window_table_l Z hw lim oa lh kh rh la
  have same := extend s agree
  have land := tab.active_bounded_l Z hw lim la.1 ⟨kh,R,α,oa,lh⟩
    ⟨(s.graph.bound_l fr.move).2,S',lt⟩ target low agree
  have get u ut bound := cf.transitive_l Z (land u ut bound)
  have dom := fn0_of_function_l k tab.real.inject.1
  have hit := push.active_height_l Z hw s lt next la.1 ob get co all dom
    (ja_value_trans_l K ll) out same oe eh fr.move num
  have closed := (ja_value_closed_l K oe ll)
  obtain_dep ⟨_,_,γ,og,lg⟩ := target
  have code := s.window_relation_l Z hw h link same dom co closed (ja_value_trans_l K lg)
    (ja_value_closed_l K og lg).1 all image hit rel rs rh
  have eq := (fn0_function_l k s.graph).1.2 R S' S rs' code
  exact ⟨code,hit,eq ▸ lt,land,same⟩

end YesMetaZFC.SetTheory.InnerModel
