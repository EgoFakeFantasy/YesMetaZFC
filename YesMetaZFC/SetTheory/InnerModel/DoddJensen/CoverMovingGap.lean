import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingPredicate

/-! # 不要求谓词固定的首个遗漏层

分别使用源谓词的生成范围与目标谓词在 K 中的基数界。编码后的小传递
集先使用源缺口回收其表，再在不同的目标谓词下坍塌。这里的 θ 仅控制目标
谓词的生成范围；本文件不以 θ=τ 为假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η θ R S L N B j A a X Y T b f Q : M.Domain}
  {Φ : List Lr_formula}

structure Dj_moving_gap_d (p : M.Models KP) (ω δ κ η τ θ j R S L N a X Y : M.Domain) : Prop where
  pred : Dj_local_pred_d p ω κ δ R
  upperPred : Dj_local_pred_d p ω δ θ S
  moved : Rd_entry_d R S j
  source : Ja_value_d R η L
  target : Ja_value_d S τ N
  image : Rd_entry_d L N j
  levels : ∀ ⦃b c U⦄, Rd_entry_d b c j → Ja_value_d R b U →
    ∃ V, Rd_entry_d U V j ∧ Ja_value_d S c V
  height : Ra_height_d η L
  below : M.mem a δ
  gap : Ra_first_gap_d R η L a X Y
  cardinal : Dj_no_collapse_d p η X
  small : ∀ ⦃b T f⦄, M.mem b η → M.TransitiveSet T → M.mem T X → M.mem f X →
    M.IsSetInjectionFromTo (kp_pair_l p) f T b → M.mem T L
  generated : ∃ u s x, M.mem κ u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧ M.SuccessorOf s u ∧
    M.mem x Y ∧ Ra_bounded_d u x ∧ ¬ M.mem x L ∧ Ra_generated_d p ω R Y s x ∧
    ∀ {c W}, M.IsOrdinal c → Ja_value_d R c W → M.mem Y W →
      ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo (kp_pair_l p) f η u

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

/-- 以目标的 K 基数性支付高度、坍塌、前驱无压缩及每个真后层上的编号。 -/
theoremₛ Dj_lift_d.moving_gap_l {t : D.Domain}
    (ut : t.val = τ) (ct : D.IsCardinal J t)
    (hd : M.IsHartogsNumber I δ μ) (inf : M.IsInfiniteCardinal I ω μ)
    (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (pred : Dj_local_pred_d k ω κ δ R) (upper : Dj_local_pred_d k ω δ θ S)
    (rs : Rd_entry_d R S j) (ll : Ja_value_d R η L) (nt : Ja_value_d S τ N) (ln : Rd_entry_d L N j)
    (sq : M.IsCartesianProduct I Q κ κ) (miss : Dj_missing_d k ω κ Q A) :
    ∃ a X Y, Dj_moving_gap_d k ω δ κ η τ θ j R S L N a X Y := by
  subst τ
  have im := dj_core_inner_l Z ω
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have wt := lim.1.transitive δ dt ω wd
  have cn := upper.2.1.jensen_l Z hw lim.1 nt
  have m := g.toLr_map_d
  obtain_dep ⟨x,cx,loc,out⟩ := miss
  have absent : ¬ M.mem x L := by
    intro xl
    obtain_dep ⟨z,xz⟩ := m.value_l (m.trans L (m.src_l ln) x xl)
    exact out (g.low_code_l Z hw g.above sq loc xz (cn.transitive_l Z ((m.mem_l Z hw xz ln).mp xl)))
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K R δ
  have hered := dj_bounded_hered_l C hw wd cd (v := v) g.upper sq cx loc
  have xh := (pred.level_l C hw wd cd g.upper lh (fun _ h => h) x).mpr hered
  have ld := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
  obtain_dep ⟨a,X,Y,ad,gap⟩ := ra_first_gap_l Z g.height ld ll lh g.above xh
    ((ra_bounded_iff_l sq).mpr loc) absent
  have height : Ra_height_d η L := by
    have ht := upper.2.1.predicate_height_l C hw wt ct dt nt upper.1
    have notIn : ¬ M.mem η L := fun el => KP.mem_irrefl_d k t.val
      ((ht t.val).mpr ⟨(m.mem_l Z hw g.image ln).mp el,lim.1⟩)
    intro z
    refine ⟨fun ze => ⟨ja_value_ordinals_l K g.height ll z ze,g.height.mem ze⟩,?_⟩
    rintro ⟨zl,oz⟩
    rcases KP.ordinal_trichotomy_l k oz g.height with rfl | lt | gt
    · exact (notIn zl).elim
    · exact lt
    · exact (notIn (ja_value_trans_l K ll z zl η gt)).elim
  have small : ∀ ⦃b T f⦄, M.mem b η → M.TransitiveSet T → M.mem T X → M.mem f X →
      M.IsSetInjectionFromTo I f T b → M.mem T L := by
    intro b T f be tr tx fx inj
    obtain_dep ⟨_,_,_,sub,sl,pl,iso⟩ := gap.code_l Z be tr tx fx inj
    exact g.predicate_collapse_l C hw ct wt dt upper.2.1 upper.1 ln nt be sub sl pl iso
  have card : Dj_no_collapse_d k η X := by
    rcases KP.ordinal_trichotomy_l k g.height gap.ordinal with eq | lt | gt
    · have same := ja_value_unique_l K (eq ▸ ll) gap.level
      exact same ▸ g.no_collapse_l Z hw rfl ct ln cn
    · intro u ue f fx inj
      have el := small ue g.height.transitive (ja_value_ordinals_l K gap.ordinal gap.level η lt) fx inj
      exact KP.mem_irrefl_d k η ((height η).mpr ⟨el,g.height⟩)
    · exact (KP.mem_irrefl_d k a (gap.above a gt)).elim
  have le := (m.limit_l Z hw g.image).mpr lim
  exact ⟨a,X,Y,pred,upper,rs,ll,nt,ln,(fun _ _ _ bc lu => lr_moving_map_l Z hw read rs m bc lu),
    height,ad,gap,card,small,gap.number_l Z le ll height hw g.above pred.1⟩

end YesMetaZFC.SetTheory.InnerModel
