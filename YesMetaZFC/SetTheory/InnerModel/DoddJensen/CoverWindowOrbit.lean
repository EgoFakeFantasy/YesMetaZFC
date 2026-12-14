import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRead

/-! # 同层回拉后复原归约结构

先在实际层上取规范生成参数，再从同一参数建主码、归约及名字机。
若回拉已经回到同一基与同一上层谓词，参数原像的生成性足以识别
下一层，不需要把新谓词当作原层元素。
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


/-- 同高回拉的单步刚性与下一步实际读名机。 -/
theoremₛ dj_window_orbit_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (ca : Dj_core_d k ω A) (cu : Dj_core_d k ω U)
    (pr : Ra_pr1_d k ω c X θ) (low : M.MemberSubset θ X) (wt : M.mem ω θ)
    (px : M.mem p X) (tag : KPair_d M p A t) (gen : Ra_r1_gen_d k ω c X θ p) :
    ∃ u v β B Q d S, M.mem u X ∧ KPair_d M u A v ∧ Ra_r1_gen_d k ω c X θ u ∧
      ∃ h : Ra_r1_d k ω A α c X θ u β B Q d S,
        (∃ D G, Dj_names_d k ω h.model sx D G) ∧
        ∀ {l N j b ν γ Y V e W}, ∀ sa : Spred_d I l X A N,
          Spred_s0map_d I l N l N j sa.1 sa.1 → Rd_entry_d A A j → Rd_entry_d b u j →
          Ra_pr1_d k ω c X ν → Ra_r1_d k ω A α c X ν b γ Y V e W → Ra_r1_gen_d k ω c X ν b →
          ν = θ ∧ b = u ∧ γ = β ∧ Y = B ∧ V = Q ∧ e = d ∧ W = S := by
  obtain_dep ⟨u,v,ux,key,names,fix⟩ := dj_window_marked_l Z oa lx px tag gen
  obtain_dep ⟨Q,code⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := θ) (p := u) hw
  obtain_dep ⟨β,B,d,S,h⟩ := ra_r1_exists_l Z hw oa lx low pr code
  have lim := ja_pr1_limit_l Z hw oa lx low pr
  obtain_dep ⟨φ,dφ,cφ,read⟩ := h.window_names_l Z hw oa lx sx amen lim names
  obtain_dep ⟨D,G,machine,_⟩ := h.presentation_l Z hw oa lx pr sx ux wt amen ca cu dφ cφ read
  refine ⟨u,v,β,B,Q,d,S,ux,key,names,h,⟨D,G,machine⟩,?_⟩
  intro l N j b ν γ Y V e W sa g aa bu pr' h' gen'
  have eq := pr'.unique_l k pr
  subst ν
  obtain ⟨be,same⟩ := fix sa g aa bu gen'
  have ve := (same code h'.code).symm
  have gb := ja_index_le_of_ordinals_l Z hw h'.index.1 h.index.1 h'.level h.level
    (fun x xy ox => ((h.height x).mp ((h'.height x).mpr ⟨xy,ox⟩)).1)
  have bg := ja_index_le_of_ordinals_l Z hw h.index.1 h'.index.1 h.level h'.level
    (fun x xb ox => ((h'.height x).mp ((h.height x).mpr ⟨xb,ox⟩)).1)
  have ge := Z.1.eq_of_same_members γ β (fun x => ⟨gb x,bg x⟩)
  subst γ
  have ye := ja_value_unique_l K h'.level h.level
  subst Y
  subst V
  obtain ⟨ee,ws⟩ := spred_unique_l I Z.1 h'.model h.model
  exact ⟨rfl,be,rfl,rfl,rfl,ee,ws⟩

end YesMetaZFC.SetTheory.InnerModel
