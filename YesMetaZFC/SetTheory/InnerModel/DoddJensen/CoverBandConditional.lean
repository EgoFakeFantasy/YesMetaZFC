import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandPick

/-! # 仅在有解坐标上实现见证

旧的 active_partial_l 将外迹回装为原层元素。在真窗口中这个回装未给出；
改在共同内支撑上使用实际有解域，最后才读外索引。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k





variable {G P ρ : M.Domain}

def Dj_band_select_d (k : M.Models KP) (src : Spred_d (kp_pair_l k) c H P R)
    (κ G : M.Domain) : Prop :=
  let N := smdl_structure_l (kp_pair_l k) (R := R) src.1.2.1
  ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
    ∀ h : Fin n → M.Domain, (∀ i, M.mem (h i) G) →
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∀ ξ : Env N n,
      (∀ l, Rd_entry_d i (ξ.bound l).val (h l)) → Formula.satisfies ξ (.existsE φ) →
      ∃ y : N.Domain, Rd_entry_d i y.val g ∧ Formula.satisfies (ξ.push y) φ

variable (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
  (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
  (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
  (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
  (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
  (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
  (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

include Z hw fr lim lx ht xe xh ke kn oa lh src amen ah proj low

theoremₛ Dj_band_pool_d.band_conditional_l (pool : Dj_band_pool_d k ω κ η c H E G) :
    Dj_band_select_d k src κ G := by
  intro n φ hp cp h hg
  obtain_dep ⟨s,e,U,se,ee,fe,sp,r,ru,cr⟩ :=
    pool.band_common_l Z hw fr lim lx ht xe xh ke kn oa lh src amen ah h hg
  have sm := xh s (ja_value_ordinals_l K lim.1 lx s se)
  have sh := (ja_value_trans_l K lh) s sm
  let Valid (v : M.Domain) := ∃ ξ : Env N n, (∀ l, Rd_entry_d v (ξ.bound l).val (r l)) ∧
    ∃ y, Formula.satisfies (ξ.push y) φ
  have row : ∃ g, M.mem g U ∧ ∀ x, M.mem x s → Valid x →
      ∃ ζ : Env N (n+1), (∀ l, Rd_entry_d x (ζ.bound l).val (Fin.cases g r l)) ∧
        Formula.satisfies ζ φ := by
    by_cases ne : ∃ x, M.mem x s ∧ Valid x
    · exact sp.band_partial_l Z hw oa lh src amen ah proj (low s se) sh sm r ru hp cp ne
    obtain_dep ⟨g,gu,_⟩ := sp.amen_constant_l Z hw oa lh src amen ah sh ah
    exact ⟨g,gu,fun x xs vx => (ne ⟨x,xs,vx⟩).elim⟩
  obtain_dep ⟨g,gu,ok⟩ := row
  obtain_dep ⟨v,vg,cv⟩ := pool.band_column_l Z se ee fe sp gu
  refine ⟨v,vg,fun i ik ξ val sat => ?_⟩
  obtain_dep ⟨x,xs,ix⟩ := fe.2.1 i ik
  have active : ∀ l, Rd_entry_d x (ξ.bound l).val (r l) :=
    fun l => ((cr l).value_l fe ((sp _).mp (ru l)).1 ix).mp (val l)
  obtain ⟨ζ,ev,yes⟩ := ok x xs ⟨ξ,active,(Formula.satisfies_exists_iff ..).mp sat⟩
  refine ⟨ζ.bound 0,(cv.value_l fe ((sp g).mp gu).1 ix).mpr (ev 0),
    (Formula.closed_env_l φ cp (ρ := ζ) (η := ξ.push (ζ.bound 0)) ?_).mp yes⟩
  exact funext (Fin.cases rfl (fun l => Subtype.ext
    ((fn0_function_l k ((sp _).mp (ru l)).1).1.2 x _ _ (ev l.succ) (active l))))

end YesMetaZFC.SetTheory.InnerModel
