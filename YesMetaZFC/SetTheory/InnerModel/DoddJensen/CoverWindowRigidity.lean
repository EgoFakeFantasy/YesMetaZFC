import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLedger

/-! # 高度为一的主码回拉二择

对实际的低层询问（使用主码 V）与前驱 H 中不存在的截面 D，
反拉第一投影。若未触发较小谓词逃逸，则原基、上层、所选生成参数、
主码及下层均逐一相等；上层相等并不单独当作下层谓词相等的证据。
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


theoremₛ Ra_r1_d.window_rigidity_l {e W r u' a' i' s' w}
    (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H)
    (sh : Spred_d I e H A W) (pr : Ra_pr1_d k ω e H θ)
    (ph : M.mem p H) (h : Ra_r1_d k ω A δ e H θ p r Y V d S)
    (sel : ∀ {g b n v Z' P' l N}, Spred_s0map_d I e W e W g sh.1 sh.1 →
      Rd_entry_d A A g → Rd_entry_d b p g →
      Ra_pr1_d k ω e H n → Ra_r1_d k ω A δ e H n b v Z' P' l N → Ra_r1_gen_d k ω e H n b →
      n = θ ∧ b = p ∧ v = r ∧ Z' = Y ∧ P' = V ∧ l = d ∧ N = S)
    (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (ht : Ra_height_d ν X) (lim : M.IsLimitOrdinal ν)
    (sx : Spred_d I c X U R) (f : Spred_s1map_d I c R d S j sx.1 h.model.1)
    (col : Ra_column_amen_d X U ν)
    (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j)
    (zz : Rd_entry_d ζ ζ j) (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η) (ba : Rd_entry_d B A j)
    (ze : M.mem ζ η) (ey : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (bb : Rd_entry_d w β j)
    (uu : Rd_entry_d u' u j) (aa : Rd_entry_d a' a j)
    (ii : Rd_entry_d i' i j) (ss : Rd_entry_d s' s j)
    (test : ∀ x, M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k Y V x u a i s)
    (miss : ¬ M.mem D H) :
    (γ = η ∧ B = A ∧ ν = θ ∧ α = r ∧ X = Y ∧ U = V ∧ c = d ∧ R = S) ∨ (M.mem γ η ∧ M.mem B E ∧
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q B ∧
        Ja_member_d Q D ∧ Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E) := by
  obtain_dep ⟨L,F,l,N,g,b,ol,lf,ld,sf,m,bg,bp,pj,gen,red,_⟩ :=
    h.window_reassembly_l Z hw od lh sh pr ph oa lx ht lim sx (f.s0_l I) ba col
  obtain_dep ⟨τ,T,G,ot,tl,book,qt,qu⟩ :=
    red.window_ledger_l Z hw ol lf sf (m.inject.1.input_mem_of_pairMember bp)
  have ty := ja_value_trans_l K h.level
  have ah := h.initial A (f.inject.1.output_mem_of_pairMember ba)
  have eh : M.MemberSubset E H := fun x xe => h.initial x (ey x xe)
  rcases f.window_stack_match_l Z sx h.model oa lx ty oe ee zz fix le rel ba ze ey num be bb
      uu aa ii ss test od lh ah eh miss ol lf red.index.2.1 ld ot tl book qt qu with
    ⟨same,base,index,full⟩ | esc
  · subst B
    subst L
    subst F
    obtain ⟨ep,nw⟩ := spred_unique_l I Z.1 sf sh
    subst l
    subst N
    obtain ⟨eq,_,ar,xy,uv,cd,rs⟩ := sel (m.s0_l I) bg bp pj red gen
    exact .inl ⟨same,rfl,eq,ar,xy,uv,cd,rs⟩
  exact .inr esc

end YesMetaZFC.SetTheory.InnerModel
