import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowInternal

/-! # 主码回拉链与严格上界

Y 是末次询问的目标，H 是包含原窗口的上层；两者不预设相同。
若低链顶 F 的指标 L 严格小于 H 的指标，则同基回拉将每个主码
收回 H；它还会收回所问的缺码。因此只剩全高或较小基谓词逃逸。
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

theoremₛ Spred_s1map_d.window_stack_match_l {u' a' i' s'}
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (ty : M.TransitiveSet Y) (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η) (ba : Rd_entry_d B A j)
    (ze : M.mem ζ η) (ey : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (bb : Rd_entry_d ν β j)
    (uu : Rd_entry_d u' u j) (aa : Rd_entry_d a' a j)
    (ii : Rd_entry_d i' i j) (ss : Rd_entry_d s' s j)
    (test : ∀ x, M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k Y V x u a i s)
    (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H) (ah : M.mem A H)
    (eh : M.MemberSubset E H) (miss : ¬ M.mem D H)
    (ol : M.IsOrdinal L) (lf : Ja_value_d B L F)
    (al : M.MemberSubset α L) (ld : M.MemberSubset L δ)
    (ot : M.IsOrdinal τ) (tl : ∀ x, M.mem x τ → M.mem x L ∨ x = L)
    (stack : Dj_window_stack_d k B τ T g) (qt : M.mem q T) (qu : Rd_entry_d q U g) :
    (γ = η ∧ B = A ∧ L = δ ∧ F = H) ∨ (M.mem γ η ∧ M.mem B E ∧
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q B ∧
        Ja_member_d Q D ∧ Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E) := by
  have hb : Ja_member_d B B := ⟨α,X,oa,lx,h.inject.1.input_mem_of_pairMember ba⟩
  have hu := stack.relative_l Z ot hb q qt U qu
  rcases h.window_alternatives_l Z sx sy oa lx hu ty oe ee zz fix le rel ba ze ey num be bb
      uu aa ii ss test (fun de => miss (eh D de)) with ⟨eq,base⟩ | esc
  · subst B
    have tx := ja_value_trans_l K lx
    have cl := (ja_value_closed_l K oa lx).1
    have low ξ (xe : M.mem ξ η) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ := by
      obtain_dep ⟨f,fe,inj⟩ := num ξ (le.low ξ xe)
      exact ⟨f,ey f fe,inj⟩
    obtain ⟨_,pts⟩ := h.window_fixed_l Z sx sy tx ty cl oe ee zz fix low
    have read x : M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u' a' i' s' := by
      rw [test x]
      exact and_congr_right fun xb =>
        (h.probe_l Z sx sy tx ty (pts x (eq.symm ▸ oe.transitive β be x xb)) uu aa ii ss).symm
    rcases KP.ordinal_trichotomy_l k ol od with same | lt | lt
    · have high : F = H := ja_value_unique_l K (same ▸ lf) lh
      exact .inl ⟨eq,rfl,same,high⟩
    · have td : M.MemberSubset τ δ := by
        intro x xt
        rcases tl x xt with xl | eq
        · exact ld x xl
        exact eq.symm ▸ lt
      have uh := stack.inside_l Z od lh ah td q qt U qu
      have ad : M.mem α δ := by
        rcases KP.ordinal_trichotomy_l k oa ol with eq' | less | less
        · exact eq'.symm ▸ lt
        · exact ld α less
        exact (KP.mem_irrefl_d k L (al L less)).elim
      exact (miss (dj_window_inside_l Z od lh (ja_value_mem_l K ad lx lh) uh
        (eh β (le.low β be))
        (h.inject.1.input_mem_of_pairMember uu) (h.inject.1.input_mem_of_pairMember aa)
        (h.inject.1.input_mem_of_pairMember ii) (h.inject.1.input_mem_of_pairMember ss) read)).elim
    exact (KP.mem_irrefl_d k δ (ld δ lt)).elim
  exact .inr esc

end YesMetaZFC.SetTheory.InnerModel
