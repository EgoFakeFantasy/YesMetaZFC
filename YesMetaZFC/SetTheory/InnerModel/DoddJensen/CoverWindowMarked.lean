import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOrder

/-! # 同高回拉中对偶参数及第一主码的复原

求最小的生成参数，允许任意模型内值作第二坐标；首坐标是基关系 A。
回拉图只需在原基语言中有界初等并固定 A。此处不假设额外谓词属于层内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


/-- 在模型内选定带 A 标记的参数。对同层、同谓词的回拉，
一旦参数原像确实生成源层，则真实第一主码相同。 -/
theoremₛ dj_window_marked_l
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (px : M.mem p X) (tag : KPair_d M p A t) (gen : Ra_r1_gen_d k ω d X θ p) :
    ∃ u v, M.mem u X ∧ KPair_d M u A v ∧ Ra_r1_gen_d k ω d X θ u ∧
      ∀ {c R j b}, ∀ sx : Spred_d I c X A R, Spred_s0map_d I c R c R j sx.1 sx.1 →
        Rd_entry_d A A j → Rd_entry_d b u j → Ra_r1_gen_d k ω d X θ b →
          b = u ∧ ∀ {Q T}, Ra_mc_d k ω d X θ u Q → Ra_mc_d k ω d X θ b T → Q = T := by
  obtainₛ D, read := ⟪x ∈ X | ∃ v, kpair0_sat_l(x,A,v)⟫
  obtain_dep ⟨u,ux,ud,names,fix⟩ := dj_window_best_l Z oa lx px ((read p).mpr ⟨px,t,tag⟩) gen
  obtain_dep ⟨_,v,key⟩ := (read u).mp ud
  refine ⟨u,v,ux,key,names,?_⟩
  intro c R j b sx h aa bu gn
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨x,y,xa,_,pair⟩ := h.kpair_preimage_l k sx sx tx tx bu key
  have eq := h.inject.2 x A A xa aa
  subst x
  have bd := (read b).mpr ⟨h.inject.1.input_mem_of_pairMember bu,y,pair⟩
  have e := fix sx h bu bd gn
  subst b
  exact ⟨rfl,fun hQ hT => hQ.unique_l k hT⟩

end YesMetaZFC.SetTheory.InnerModel
