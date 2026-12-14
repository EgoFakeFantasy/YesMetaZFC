import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateFull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary

/-! # 临界点大小的可移动关系谓词

通过有限反射得到两个不同谓词之间的 Jensen 层图；大种子提供目标关系，
小种子只用于在壳中恢复遗传片段，并不要求大谓词被临界点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
section
variable {M : Structure.{u}} {ω μ κ δ τ η R S P Q T E A j B X Y x f : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

private set_predicate Dj_moving_rel_d / dj_moving_rel_m (i R) in M using Z.1 :=
  ⟪∀ p ∈ R, ∃ u ∈ i, ∃ v ∈ i, kpair0_sat_l(p,u,v)⟫

theoremₛ Dj_hull_map_d.moving_relation_l (h : Dj_hull_map_d k ω μ δ κ B j Φ)
    (rs : Rd_entry_d R S j) (rel : M.IsSetRelationOn I S δ) :
    M.IsSetRelationOn I R κ := by
  let φ := dj_moving_rel_m (.newest : Term 2) (.bound 1)
  let ρ (b x : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => x),fun _ => b⟩
  have sat b x : Formula.satisfies (ρ b x) φ ↔ Dj_moving_rel_d b x := dj_moving_rel_sat_l Z ..
  have eq := h.toLr_map_d.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (ρ κ R) (ρ δ S) (Fin.cases h.move (fun _ => rs))
  have rd : Dj_moving_rel_d δ S := by
    intro p ps
    obtain_dep ⟨u,v,pair⟩ := rel.1 p ps
    obtain ⟨ud,vd⟩ := rel.2 u v ⟨p,pair,ps⟩
    exact ⟨u,ud,v,vd,pair⟩
  have rk := (sat κ R).mp (eq.mpr ((sat δ S).mpr rd))
  constructor
  · intro p pr
    obtain_dep ⟨u,_,v,_,pair⟩ := rk p pr
    exact ⟨u,v,pair⟩
  · rintro u v ⟨p,pair,pr⟩
    obtain_dep ⟨_,uk,_,vk,tag⟩ := rk p pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
    exact ⟨uk,vk⟩

variable (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),
    by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) (rs : Rd_entry_d R S j)
include read rs

theoremₛ lr_moving_map_l {a b} (m : Lr_map_d k ω B j Φ) (ab : Rd_entry_d a b j) (level : Ja_value_d R a X) :
    ∃ Y, Rd_entry_d X Y j ∧ Ja_value_d S b Y := by
  let N := rt_model_l B m.ne_l
  let r : N.Domain := ⟨R,m.src_l rs⟩
  let u : N.Domain := ⟨a,m.src_l ab⟩
  obtain_dep ⟨L,lev⟩ := ja_value_exists_l m.native r u
  have raw : Ja_value_d R a L.val := Ja_value_d.image_l (M := N) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := r) (a := u) (Y := L) lev
  obtain rfl := ja_value_unique_l K level raw
  obtain_dep ⟨Y,ly⟩ := m.value_l L.property
  let ρ : Env N 3 := ⟨Fin.cases r (Fin.cases u (fun _ => L)),fun _ => r⟩
  let σ : Env M 3 := ⟨Fin.cases S (Fin.cases b (fun _ => Y)),fun _ => S⟩
  have eq := m.sat_l Z hw read ρ σ (Fin.cases rs (Fin.cases ab (fun _ => ly)))
  exact ⟨Y,ly,(ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mp
    (eq.mp ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr lev))⟩

end

variable {M : Structure.{u}} {ω μ δ κ B j L N t T R S : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
variable {d : D.Domain}
include hw

/-- K 内大小至多 δ 的传递种子只需要 δ 上的一个关系。 -/
theoremₛ Dj_local_seed_d.supported_predicate_l (cd : D.IsCardinal J d)
    {θ} (seed : Dj_local_seed_d k ω d.val θ T) :
    ∃ S, Dj_local_pred_d k ω d.val θ S := by
  have im := dj_core_inner_l Z ω
  let u : D.Domain := ⟨T,seed.2.1.1⟩
  obtain_dep ⟨a,ca,f,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) u
  obtain_dep ⟨_,inj⟩ := dj_small_core_l Z hw (a := u) (d := d) seed.2.1
  have ad : M.MemberSubset a.val d.val := by
    rcases ca.eq_or_mem_of_cardinalLessOrEqual W J cd
        (ZF.exists_compositionInjection W J bij.1 inj) with rfl | lt
    · exact fun _ h => h
    · have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cd.1
      exact od.transitive _ lt
  have tr : D.TransitiveSet u := fun x xt y yx => seed.1 x.val xt y.val yx
  obtain_dep ⟨R,rel,iso⟩ := wc_pullback_l W tr bij
  have out : M.IsSetRelationOn I R.val a.val := by
    constructor
    · intro p pr
      obtain_dep ⟨x,y,pair⟩ := rel.1 ⟨p,R.property.transitive_l Z pr⟩ pr
      exact ⟨x.val,y.val,Model.Forcing.Internal.image_kpair_l (M := D) (N := M) e im.full pair⟩
    · intro x y xy
      obtain_dep ⟨u,v,rfl,rfl,uv⟩ := KP.kp_edge_reflect_l l k e im.inj im.full rel.1 xy
      exact ⟨(rel.2 u v uv).1,(rel.2 u v uv).2⟩
  obtain_dep ⟨A,tc,all⟩ := seed.2.2
  have oa := (KP.kp_ord_image_l l k e im.inj im.full).mp ca.1
  exact ⟨R.val,⟨out.1,fun x y xy => ⟨ad x (out.2 x y xy).1,ad y (out.2 x y xy).2⟩⟩,R.property,
    fun x hx => ja_relation_seed_l Z oa out (wc_image_l W.1 Z.1 e im.inj im.full iso) tc.2.1 (all x hx)⟩

/-- 只让小种子被逐点固定。大谓词不必固定，原像生成所有 δ 以下遗传小集。 -/
theoremₛ Dj_hull_map_d.pull_predicate_l (hd : M.IsHartogsNumber I δ μ)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ) (td : M.mem t δ)
    (small : Dj_local_seed_d k ω t δ T) (hit : ∃ x, Rd_entry_d x t j) (hitT : ∃ x, Rd_entry_d x T j)
    (rs : Rd_entry_d R S j) (rel : M.IsSetRelationOn I S δ) (cs : Dj_core_d k ω S)
    (ln : Rd_entry_d L N j) {η} (oe : M.IsOrdinal η) (ll : Ja_value_d R η L)
    (all : ∀ x, Dj_hered_d k ω δ x → M.mem x N) : Dj_local_pred_d k ω κ δ R := by
  obtain ⟨_,_,fix⟩ := g.fixed_seed_l C hw hd td hit small hitT
  obtain_dep ⟨A,ta,gen⟩ := small.2.2
  have an := all A ⟨T,t,td,small.1,ta.2.1,small.2.1⟩
  have al := (g.toLr_map_d.mem_l Z hw (fix A ta.2.1) ln).mpr an
  have ha : Ja_member_d R A := ⟨η,L,oe,ll,al⟩
  refine ⟨g.moving_relation_l Z hw rs rel,g.pull R S rs cs,?_⟩
  intro x hx
  have im := (ja_class_l Z R).inner_l
  obtain_dep ⟨v,vx⟩ := (gen x hx).enclosed_l Z (ja_model_zf_l Z R)
    (Subtype.val : (ja_model_l Z R).Domain → M.Domain) im.inj im.full im.ord (t := ⟨A,ha⟩)
  exact vx ▸ v.property

end YesMetaZFC.SetTheory.InnerModel
