import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFirstSide
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalHull

/-! # 活跃长超幂与 K 中第一完整层的比较

共尾的低部图把整个目标 H 层放入超幂；反向的子集断言用实迭代性。
这里不假定长超幂或其活跃谓词是 K 元素。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t Z₀ : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_iterable_d.first_match_l {a b F A L G P : Core.Domain} {H N m r}
    (it : Dj_iterable_d k θ T W) (wt : M.MemberSubset W T)
    (atop : M.mem a.val θ) (vb : Core.mem a b) (wb : M.mem ω b.val)
    (cb : Core.IsCardinal J b)
    (level : Dj_low_level_d l a b F P L A G) (pow : Core.IsPowerSetOf P a)
    (earlier : Dj_iterable_d k b.val A.val G.val)
    (target : Dj_region_d k ω b.val N) (covered : Ra_cofinal_d N r)
    (same : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m)
    (lx : Ra_level_d U H) (emb : Spred_s1_emb_d I H U T W m)
    (co : Ra_cofinal_d T m) (move : Rd_entry_d κ a.val m)
    (ord : M.IsOrdinal α) :
    M.MemberSubset N T ∧
    ∃ γ T' W' A' G', M.mem α γ ∧ M.IsLimitOrdinal γ ∧
      Dj_iterate_d k θ T W γ γ T' W' ∧ Dj_iterate_d k b.val A.val G.val γ γ A' G' ∧
      ((T' = A' ∧ W' = G' ∧ ¬ Dj_collected_d H κ) ∨
       (Dj_initial_d A' G' T' W' ∧ M.mem A' T' ∧ Dj_collected_d H κ)) := by
  obtain_dep ⟨_,_,_,_,src,dst,s⟩ := emb
  obtain_dep ⟨_,_,lt⟩ := (it.stage_l Z).level
  have tr := ja_value_trans_l K lt
  have nt : M.MemberSubset N T := by
    intro y yn
    obtain_dep ⟨u,v,uv,yv⟩ := covered y yn
    exact tr v (s.inject.1.output_mem_of_pairMember (same _ _ uv)) y yv
  obtain ⟨ga,least,full⟩ := level.first_side_l Z hw pow
  have eq x (sub : M.MemberSubset x a.val) : M.mem x T ↔ M.mem x A.val := by
    rw [full x sub]
    constructor
    · exact fun xt => it.subset_core_l Z hw xt (fun y hy => (it.stage_l Z).ordinal.transitive _ atop _ (sub y hy))
    · intro cx
      obtainₛ R',sq := ⟪a.val ×ₖ a.val⟫
      exact nt _ ((target x).mpr (dj_bounded_hered_l C hw wb cb vb sq cx (.inl sub)))
  have transfer := (s.s0_l I).collected_l (src := src) (dst := dst) Z lx tr co move
  obtain_dep ⟨γ,T',W',A',G',ag,lg,p,q,comp⟩ := dj_compare_l Z ord it earlier
  refine ⟨nt,γ,T',W',A',G',ag,lg,p,q,?_⟩
  rcases p.bucket_compare_l Z hw q wt ga atop vb eq least comp with
      ⟨st,sw,no⟩ | ⟨ini,mem,yes⟩
  · exact .inl ⟨st,sw,fun h => no (transfer.mp h)⟩
  · exact .inr ⟨ini,mem,transfer.mpr yes⟩


end YesMetaZFC.SetTheory.InnerModel
