import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRigidity

/-! # 规范化后选择一次，适用于所有第一主码测试

只输入可生成的带标记参数。规范化、主码、下层、名字机和任意测试的
二择共用同一次选择，不额外要求生成参数已经最小。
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


theoremₛ dj_window_first_l {e W}
    (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) (lh : Ja_value_d A δ H)
    (sh : Spred_d I e H A W) (ca : Dj_core_d k ω A)
    (pr : Ra_pr1_d k ω e H θ) (low : M.MemberSubset θ H) (wt : M.mem ω θ)
    (ph : M.mem p H) (tag : KPair_d M p A t) (gen : Ra_r1_gen_d k ω e H θ p) :
    ∃ b v r Y V d S, M.mem b H ∧ KPair_d M b A v ∧ Ra_r1_gen_d k ω e H θ b ∧
      ∃ h : Ra_r1_d k ω A δ e H θ b r Y V d S,
        (∃ D G, Dj_names_d k ω h.model sh D G) ∧
        ∀ {α B X ν c U R j γ η ζ E β w D u' u a' a i' i s' s},
          ∀ (_oa : M.IsOrdinal α) (_lx : Ja_value_d B α X)
          (_ht : Ra_height_d ν X) (_lim : M.IsLimitOrdinal ν)
          (sx : Spred_d I c X U R) (_f : Spred_s1map_d I c R d S j sx.1 h.model.1)
          (_col : Ra_column_amen_d X U ν)
          (_oe : M.IsOrdinal η) (_ee : Rd_entry_d γ η j)
          (_zz : Rd_entry_d ζ ζ j) (_fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
          (_le : Dj_window_domain_d A η E) (_rel : M.IsSetRelationOn I A η) (_ba : Rd_entry_d B A j)
          (_ze : M.mem ζ η) (_ey : M.MemberSubset E Y)
          (_num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
          (_be : M.mem β η) (_bb : Rd_entry_d w β j)
          (_uu : Rd_entry_d u' u j) (_aa : Rd_entry_d a' a j)
          (_ii : Rd_entry_d i' i j) (_ss : Rd_entry_d s' s j)
          (_test : ∀ x, M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k Y V x u a i s)
          (_miss : ¬ M.mem D H),
          (γ = η ∧ B = A ∧ ν = θ ∧ α = r ∧ X = Y ∧ U = V ∧ c = d ∧ R = S) ∨ (M.mem γ η ∧ M.mem B E ∧
            ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q B ∧
              Ja_member_d Q D ∧ Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E) := by
  obtain_dep ⟨b,v,r,Y,V,d,S,bh,pair,gn,h,names,sel⟩ :=
    dj_window_orbit_l Z hw od lh sh (ja_value_closed_l K od lh) ca ca pr low wt ph tag gen
  refine ⟨b,v,r,Y,V,d,S,bh,pair,gn,h,names,?_⟩
  intro α B X ν c U R j γ η ζ E β w D u' u a' a i' i s' s oa lx ht lim sx f col oe ee zz fix
    le rel ba ze ey num be bb uu aa ii ss test miss
  exact h.window_rigidity_l Z hw od lh sh pr bh (fun g aa up pj red gn' => sel sh g aa up pj red gn')
    oa lx ht lim sx f col oe ee zz fix le rel ba ze ey num be bb uu aa ii ss test miss

end YesMetaZFC.SetTheory.InnerModel
