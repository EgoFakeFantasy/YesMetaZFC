import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEnvelopeLift

/-! # 用 K 内 δ 大小的共同检验层替换幂集预约

任一 K 中 δ 大小的传递集，可与 δ、Hδᴷ 以及一张枚举图同时放入
一个在 K 中仍至多 δ 大的 Jensen 层。谓词和高度随内部坍塌一同移动。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω δ Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "m₀" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include hw

/-- 对固定的传递底集作一次有限公式反射。只固定底集中的点；
原始的序数呈示、Jensen 层高与谓词均无需固定。 -/
theoremₛ dj_small_carrier_l
    (inf : M.IsInfiniteCardinal I ω δ) (wd : M.mem ω δ) (dy : M.mem δ Y)
    (tr : M.TransitiveSet Y) (size : M.CardinalLessOrEqual I Y δ) :
    ∃ R b N, M.IsOrdinal b ∧ Ja_value_d R b N ∧ M.MemberSubset Y N ∧
      M.CardinalLessOrEqual I N δ := by
  obtain_dep ⟨T,tc⟩ := ZF.tc_exists_l I Z Y
  obtain_dep ⟨d,cd,f,bij⟩ := ZFC.cardinal_rep_l I C T
  obtain_dep ⟨P,rel,iso⟩ := wc_pullback_l Z tc.1 bij
  obtain_dep ⟨a,L,oa,lev,yl⟩ := ja_relation_seed_l Z cd.1 rel iso tc.2.1 (dj_mouse_construct_self_l Z Y)
  obtainₛ D,add := ⟪Y ∪ {P}⟫
  obtainₛ E,put := ⟪D ∪ {a}⟫
  have sm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf size add) put
  have keep z hz := (put z).mpr (.inl ((add z).mpr (.inl hz)))
  have wy := tr _ dy _ wd
  obtain_dep ⟨B,j,m,low,_,hit⟩ := ZFC.lr_small_model_l C hw inf [dj_row_formula_l] sm
    (fun i iw => keep _ (tr _ wy _ iw)) (keep _ wy)
  obtain_dep ⟨_,fix⟩ := m.fixed_l Z hw tr
    (fun x xy => (hit x (keep x xy)).imp fun _ h => h.2)
  obtain_dep ⟨R,rb,rp⟩ := hit P ((put P).mpr (.inl ((add P).mpr (.inr rfl))))
  obtain_dep ⟨b,bb,ba⟩ := hit a ((put a).mpr (.inr rfl))
  let M' := rt_model_l B m.ne_l
  let r : M'.Domain := ⟨R,rb⟩
  let t : M'.Domain := ⟨b,bb⟩
  obtain_dep ⟨N,val⟩ := ja_value_exists_l m.native r t
  have read : dj_row_formula_l ∈ [dj_row_formula_l] := .head _
  obtain_dep ⟨L',nl⟩ := m.value_l N.property
  let ρ : Env M' 3 := ⟨Fin.cases r (Fin.cases t (fun _ => N)),fun _ => r⟩
  let σ : Env M 3 := ⟨Fin.cases P (Fin.cases a (fun _ => L')),fun _ => P⟩
  have same := m.sat_l Z hw read ρ σ (Fin.cases rp (Fin.cases ba (fun _ => nl)))
  have high : Ja_value_d P a L' := (ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mp
    (same.mp ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr val))
  obtain rfl := ja_value_unique_l m₀ high lev
  have ord := m.delta_l Z hw (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l ..) ⟨fun _ => b,fun _ => b⟩ ⟨fun _ => a,fun _ => a⟩ (fun _ => ba)
  have ob : M.IsOrdinal b := (KP.ord0_sat_l k ..).mp (ord.mpr ((KP.ord0_sat_l k ..).mpr oa))
  have small := Ja_value_d.image_l (M := M') (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := r) (a := t) (Y := N) val
  obtainₛ _,inc := ⟪N.val ↪ B⟫ using I via (m.trans _ N.property)
  obtain_dep ⟨_,num⟩ := low
  exact ⟨R,b,N.val,ob,small,fun z zy => (m.mem_l Z hw (fix z zy) nl).mpr
    (ja_value_trans_l m₀ lev Y yl z zy),ZF.exists_compositionInjection Z I inc num⟩

/-- 用遗传界把目标 Y 与一张包含全部低对象的表同时固定。即使 δ 本身
并非 H 的元素，δ 和 H 也都是这个检验层中的元素。 -/
theoremₛ dj_table_carrier_l {H F : M.Domain}
    (inf : M.IsInfiniteCardinal I ω δ) (wd : M.mem ω δ)
    (tr : M.TransitiveSet Y) (size : M.CardinalLessOrEqual I Y δ)
    (ht : M.TransitiveSet H) (tab : M.IsSetBijectionFromTo I F δ H) :
    ∃ R b N, M.IsOrdinal b ∧ Ja_value_d R b N ∧ M.mem Y N ∧ M.mem δ N ∧
      M.mem H N ∧ M.mem F N ∧ M.CardinalLessOrEqual I N δ := by
  obtain_dep ⟨χ,num⟩ := ZF.exists_hartogsNumber Z I δ
  obtain_dep ⟨A,layer⟩ := ZF.h_exists_l I Z (num.isCardinal Z I)
  have lim := (ZFC.hartogs_regular_l I C hw inf num).isLimitOrdinal
  have dc := (num.2 δ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ t => t))
  have wc := lim.1.transitive δ dc ω wd
  have da := ZF.h_ordinal_l I Z lim layer dc
  have ya := (layer Y).mpr (ZF.hmem_of_subset_l I Z lim tr (fun _ p => p) dc size)
  obtain_dep ⟨_,back⟩ := ZF.exists_inverseBijection Z I tab
  have ha := (layer H).mpr (ZF.hmem_of_subset_l I Z lim ht (fun _ p => p) dc ⟨_,back.1⟩)
  obtainₛ G,sq := ⟪δ ×ₖ H⟫
  have ga := ZF.h_product_limit_l Z hw lim wc layer da ha sq
  have fa := ZF.h_subsets_l I Z lim layer ga F fun p hp =>
    (sq p).mpr ((fn0_of_function_l k tab.1.1).1 p hp)
  obtainₛ U,up := ⟪{Y,δ}⟫
  obtainₛ V,vp := ⟪{H,F}⟫
  obtainₛ P,pp := ⟪{U,V}⟫
  have pa := ZF.h_pair_limit_l Z hw lim wc layer
    (ZF.h_pair_limit_l Z hw lim wc layer ya da up)
    (ZF.h_pair_limit_l Z hw lim wc layer ha fa vp) pp
  obtain_dep ⟨T,i,tc,ic,ti⟩ := (layer P).mp pa
  obtain_dep ⟨_,it⟩ := ti
  obtain_dep ⟨_,id'⟩ := (num.2 i (lim.1.mem ic)).mp ic
  have ut := tc.1 _ tc.2.1 U ((pp U).mpr (.inl rfl))
  have vt := tc.1 _ tc.2.1 V ((pp V).mpr (.inr rfl))
  have dt := tc.1 _ ut δ ((up δ).mpr (.inr rfl))
  obtain_dep ⟨R,b,N,ob,lev,sub,small⟩ :=
    dj_small_carrier_l C hw inf wd dt tc.1 (ZF.exists_compositionInjection Z I it id')
  exact ⟨R,b,N,ob,lev,sub Y (tc.1 _ ut Y ((up Y).mpr (.inl rfl))),sub δ dt,
    sub H (tc.1 _ vt H ((vp H).mpr (.inl rfl))),sub F (tc.1 _ vt F ((vp F).mpr (.inr rfl))),small⟩

end YesMetaZFC.SetTheory.InnerModel
