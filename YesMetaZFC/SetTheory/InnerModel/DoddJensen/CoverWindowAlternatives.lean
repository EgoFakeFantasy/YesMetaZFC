import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowProbe

/-! # 小壳上读同一缺码

β 有原像即可：低壳中的逐段号表与固定 ζ 自动把该原像及其以下
序数全部固定。不要求上端公式码在下端仍能作良构语法解析。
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

theoremₛ Spred_s1map_d.window_response_l {u' a' i' s'}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X) (hu : Ja_member_d B U)
    (ty : M.TransitiveSet Y) (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ)
    (be : M.mem β η) (bb : Rd_entry_d ν β j)
    (uu : Rd_entry_d u' u j) (aa : Rd_entry_d a' a j)
    (ii : Rd_entry_d i' i j) (ss : Rd_entry_d s' s j)
    (test : ∀ x, M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k Y V x u a i s) :
    Ja_member_d B D := by
  have tx := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  obtain ⟨_,pts⟩ := h.window_fixed_l Z sx sy tx ty cl oe ee zz fix num
  have ng := ((h.s0_l I).mem_l k sx sy bb ee).mpr be
  have eq := h.inject.1.1.2 ν ν β (pts ν ng) bb
  subst ν
  have og := ((h.s0_l I).ordinal_l k sx sy tx ty ee).mpr oe
  obtain_dep ⟨m,om,am⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K B m
  have hx : Ja_member_d B X := ⟨m,H,om,lh,ja_value_mem_l K am.predecessor_mem lx lh⟩
  refine hx.window_probe_l Z hu (ja_member_ordinal_l Z B (oe.mem be)) (h.inject.1.input_mem_of_pairMember uu)
    (h.inject.1.input_mem_of_pairMember aa) (h.inject.1.input_mem_of_pairMember ii)
    (h.inject.1.input_mem_of_pairMember ss) ?_
  intro x
  rw [test x]
  exact and_congr_right fun xb =>
    (h.probe_l Z sx sy tx ty (pts x (og.transitive β ng x xb)) uu aa ii ss).symm

/-! # 低壳替代定理

若基谓词 B 没有逐点升回原基 A，则从实际缺码构造 E 内的有界
谓词 Q 及相对 Q 可构造而 E 中缺失的 ζ 子集。此处不预设后者不存在。
-/

theoremₛ Spred_s1map_d.window_alternatives_l {u' a' i' s'}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X) (hu : Ja_member_d B U)
    (ty : M.TransitiveSet Y) (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η) (ba : Rd_entry_d B A j)
    (ze : M.mem ζ η) (ey : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (bb : Rd_entry_d ν β j)
    (uu : Rd_entry_d u' u j) (aa : Rd_entry_d a' a j)
    (ii : Rd_entry_d i' i j) (ss : Rd_entry_d s' s j)
    (test : ∀ x, M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k Y V x u a i s)
    (miss : ¬ M.mem D E) :
    (γ = η ∧ B = A) ∨ (M.mem γ η ∧ M.mem B E ∧
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q B ∧
        Ja_member_d Q D ∧ Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E) := by
  have tx := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have low ξ (xe : M.mem ξ η) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ := by
    obtain_dep ⟨f,fe,inj⟩ := num ξ (le.low ξ xe)
    exact ⟨f,ey f fe,inj⟩
  rcases h.window_cut_l Z sx sy tx ty cl oe ee zz fix low le rel ba with eq | ⟨ge,bE,_⟩
  · exact .inl eq
  have hd := h.window_response_l Z sx sy oa lx hu ty oe ee zz fix low be bb uu aa ii ss test
  exact .inr ⟨ge,bE,dj_window_encode_l Z oe le ze num bE be (fun x xd => ((test x).mp xd).1) hd miss⟩

end YesMetaZFC.SetTheory.InnerModel
