import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem

/-! # 相对层上附加顺从谓词的内部真值

层 `C=Jα[A]` 的构造谓词是 A，程序读的则是额外谓词 B；两者不必相等，
B 也不必属于 C。这里只用 `Ra_closed_d B C` 将一次内部反射载体上的 B 迹收入 C。
证明沿 Jensen/PredicateLocalTruth 的有界真值证书，刻意保留模型自己的 ω。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ dj_transitive_cover_l (Z : M.Models ZF) {A α C}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) :
    ∃ D, M.IsUnionOf C D ∧ (∀ U, M.mem U D ↔ M.mem U C ∧ M.TransitiveSet U) ∧
      ∀ U V, M.mem U D → M.mem V D → ∃ W, M.mem W D ∧ M.MemberSubset U W ∧ M.MemberSubset V W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtainₛ D, read := ⟪U ∈ C | Trans(U)⟫
  refine ⟨D, fun x => ⟨?_, fun ⟨U, hu, xu⟩ => tr U ((read U).mp hu).1 x xu⟩, read, ?_⟩
  · intro hx
    obtain_dep ⟨U, hu, trans, xu⟩ := ja_transitive_enclosure_l Z hC hx
    exact ⟨U, (read U).mpr ⟨hu, trans⟩, xu⟩
  · intro U V hu hv
    obtain ⟨uC, tu⟩ := (read U).mp hu
    obtain ⟨vC, tv⟩ := (read V).mp hv
    obtain_dep ⟨W, wC, un⟩ := cl.union_l k uC vC
    exact ⟨W, (read W).mpr ⟨wC, fun a ha b hb => (un b).mpr (((un a).mp ha).elim
      (fun hu => .inl (tu a hu b hb)) (fun hv => .inr (tv a hv b hb)))⟩,
      fun a ha => (un a).mpr (.inl ha), fun a ha => (un a).mpr (.inr ha)⟩

/-- 对原生内部 Σ₁ 码，真见证等价于在原层内选取传递小载体和有界真值证书。 -/
private theoremₛ dj_amen_witness_local_l (Z : M.Models ZF) {ω A B α C d R u a i s x l F r}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C B R)
    (amen : Ra_closed_d B C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (aC : M.mem a C)
    (hu : M.mem u C) (hi : M.mem i ω) (hx : M.mem x C) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d C u a i s x ↔
      ∃ U, M.mem U C ∧ M.TransitiveSet U ∧ M.mem u U ∧ M.mem x U ∧
        ∃ D, M.mem D C ∧ Ra_cut_d B U D ∧ ∃ S W, M.mem S C ∧ M.mem W C ∧
          Ra_rel_d U D S ∧ Ra_fw_local_d (ZF.modelsKP Z) W U S u a i s x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  constructor
  · rintro ⟨n, f, g, nw, sf, fill, upd, truth⟩
    have sC := rd_finite_seq_mem_l Z hw cl.1 hu nw sf
    obtain_dep ⟨U₀, u₀C, tu₀, u₀u⟩ := ja_transitive_enclosure_l Z hC hu
    obtain_dep ⟨U, uC, tu, sub, inside⟩ := rd_finite_enclosed_l k cl.1 u₀C tu₀ [s, x] (by
      intro y h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · balance [ja_transitive_enclosure_l]
      · balance [ja_transitive_enclosure_l])
    have us := inside s (by simp)
    have uU := sub u u₀u
    have xU := inside x (by simp)
    have fn : M.IsSetFunctionFromTo I s n U := ⟨sf.1, sf.2.1, fun i hi => by
      obtain_dep ⟨y, _, h⟩ := sf.2.2 i hi
      exact ⟨y, (rd_entry_transitive_l tu us h).2, h⟩⟩
    have gn := upd.function_l I (fill.function_l I fn uU) hi xU
    obtain_dep ⟨Fam, union, fam, dir⟩ := dj_transitive_cover_l Z oa hC
    obtain_dep ⟨V, vF, uv, e, D, S, hv, same', valid⟩ :=
      ha.reflect_l I Z hs union (fun U h => ((fam U).mp h).2) dir ((fam U).mpr ⟨uC, tu⟩) gn truth
    obtain ⟨vC, tv⟩ := (fam V).mp vF
    have cut : Ra_cut_d B V D := ra_cut_iff_l.mpr fun y => ⟨fun h => ⟨hv.2.1 y h, (same' y (hv.2.1 y h)).mp h⟩,
      fun ⟨hy, hb⟩ => (same' y hy).mpr hb⟩
    have dC := amen.2 V vC D cut
    have rC := ja_rel_mem_l Z oa hC vC dC hv
    have uv' := uv u uU
    have xv := uv x xU
    have vv : Ssk_wit_d I ω e V u a i s x := ⟨n, f, g, nw, fn.mono_target_l I uv, fill, upd, valid⟩
    obtain_dep ⟨W, wC, cert⟩ := ja_fw_local_l Z hw oa hC vC rC aC hv.1 uv' hi xv vv
    exact ⟨V, vC, tv, uv', xv, D, dC, cut, S, W, rC, wC, ra_rel_of_spred_l Z hv, cert⟩
  · rintro ⟨U, uC, tu, uu, xu, D, _, cut, S, W, _, _, rel, cert⟩
    obtain_dep ⟨e, eu⟩ := rel.spred_l Z ⟨u, uu⟩ (fun y hy => ((ra_cut_iff_l.mp cut) y).mp hy |>.1)
    obtain_dep ⟨n, f, g, nw, sf, fill, upd, p⟩ := cert.witness_l Z hw eu.1 uu hi xu
    have gg := upd.function_l I (fill.function_l I sf uu) hi xu
    have ev := ha.upward_l I Z eu hs tu (tr U uC)
      (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)) gg p
    exact ⟨n, f, g, nw, sf.mono_target_l I (tr U uC), fill, upd, ev⟩

/-- 原生真值测试的统一矩阵接口，供存在量词和同一张证书上的额外检验共同使用。 -/
theoremₛ dj_amen_cert_l (Z) {ω A B α C d R u a i s x l F r}
    (hw oa hC hs amen ha aC hu hi hx) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d C u a i s x ↔ (∃ U D S W : {y // M.mem y C},
      Ra_cut_d B U.val D.val ∧ Ra_swc_d (ZF.modelsKP Z) x U.val D.val S.val W.val u a i s) := by
  refine (dj_amen_witness_local_l Z hw oa hC hs amen ha aC hu hi hx).trans ⟨?_, ?_⟩
  · rintro ⟨U, uC, tr, uu, xu, D, dC, cut, S, W, sC, wC, rel, cert⟩
    exact ⟨⟨U, uC⟩, ⟨D, dC⟩, ⟨S, sC⟩, ⟨W, wC⟩, cut, tr, uu, xu, rel, cert⟩
  · rintro ⟨U, D, S, W, cut, tr, uu, xu, rel, cert⟩
    exact ⟨U.val, U.property, tr, uu, xu, D.val, D.property, cut, S.val, W.val, S.property, W.property, rel, cert⟩

/-- 所有合法内部 Σ₁ 码共享同一个层内 Σ₁ 真值式。 -/
theoremₛ dj_amen_read_l (Z) {ω A B α c C R n F r}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (amen)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (ρ.bound 2).val n F r) (hi : M.mem (ρ.bound 3).val ω) :
    Formula.satisfies ρ pr_swt_m ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  change Formula.satisfies ρ (rt_exists_m 4 (pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1)
    .newest (.bound 5) (.bound 6) (.bound 7) (.bound 8))) ↔ _
  simp only [rt_exists_m, Formula.satisfies_exists_iff, pr_swc_sat_l (ZF.modelsKP Z) hs tr]
  exact (dj_amen_cert_l Z hw oa hC hs amen ha (ρ.bound 2).property (ρ.bound 1).property hi
    (ρ.bound 0).property (s := (ρ.bound 4).val)).symm

end YesMetaZFC.SetTheory.InnerModel

/-! ## 以原层序最小化附加谓词的检查记录

程序实际读取 B；截面 V 的良序来自 Jα[A]，与 B 无关。
以下只在记录的分量上使用顺从性，最小化本身不要求 B 是层内元素。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private def Dj_amen_pack_d (k : M.Models KP) (A V u a i s w : M.Domain) : Prop :=
  ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) V) ∧ Rt_tuple_d v w ∧
    Ra_cut_d A (v 1) (v 2) ∧ Ra_swc_d k (v 0) (v 1) (v 2) (v 3) (v 4) u a i s

private noncomputable def dj_amen_pack_m {d} (A V u a i s w : Term d) : Formula 1 d :=
  rt_bexists_m 5 V (.conj (rt_tuple0_m (fun j : Fin 5 => .bound ⟨j.val, by omega⟩) (rt_lift_m 5 w))
    (.conj (ra_cut_m (rt_lift_m 5 A) (.bound 1) (.bound 2))
      (ra_swc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (rt_lift_m 5 u) (rt_lift_m 5 a) (rt_lift_m 5 i) (rt_lift_m 5 s))))

private theoremₛ dj_amen_pack_delta_l {d} (A V u a i s w : Term d) : (dj_amen_pack_m A V u a i s w).IsDelta0 :=
  rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..)))

@[simp] private theoremₛ dj_amen_pack_closed_l {d} (A V u a i s w : Term d)
    (hA : A.freeSupport = []) (hV : V.freeSupport = []) (hu : u.freeSupport = []) (ha : a.freeSupport = [])
    (hi : i.freeSupport = []) (hs : s.freeSupport = []) (hw : w.freeSupport = []) :
    (dj_amen_pack_m A V u a i s w).FreeClosed := by
  apply rt_bexists_closed_l _ _ hV
  refine ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) ?_, ra_cut_m_freeClosed _ _ _ ?_ rfl rfl, ?_⟩
  · simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using hw
  · simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using hA
  · refine_balance [ra_swc_m_freeClosed, Eq.refl]
    all_goals simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using ‹_›

private theoremₛ dj_amen_pack_sat_l (k : M.Models KP) {d} (ρ : Env M d) (A V u a i s w : Term d) :
    Formula.satisfies ρ (dj_amen_pack_m A V u a i s w) ↔
      Dj_amen_pack_d k (A.eval ρ) (V.eval ρ) (u.eval ρ) (a.eval ρ) (i.eval ρ) (s.eval ρ) (w.eval ρ) := by
  rw [dj_amen_pack_m, rt_bexists_sat_l]
  simp only [Formula.satisfies_conj_iff, rt_tuple0_sat_l k.1, ra_cut_sat_l, ra_swc_sat_l k, rt_lift_eval_l]
  exact exists_congr fun v => and_congr_right fun _ => by
    rw [show (fun j : Fin 5 => (Term.bound ⟨j.val, by omega⟩).eval (rt_push_d ρ 5 v)) = v
      from funext (rt_push_new_l ρ v)]
    rfl

set_predicate_rule dj_amen_pack := dj_amen_pack_sat_l

private theoremₛ dj_amen_pack_trace_l (k : M.Models KP) {A E C V u a i s w}
    (tr : M.TransitiveSet V) (hV : M.MemberSubset V C) (hw : M.mem w V)
    (same : ∀ y, M.mem y V → (M.mem y A ↔ M.mem y E)) :
    Dj_amen_pack_d k A C u a i s w ↔ Dj_amen_pack_d k E V u a i s w := by
  have cut {U D} (hU : M.mem U V) : Ra_cut_d A U D ↔ Ra_cut_d E U D := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun y => iff_congr Iff.rfl (and_congr_right fun hy => same y (tr U hU y hy))
  constructor
  · rintro ⟨v, _, pack, h, cert⟩
    have inV := Rt_tuple_d.members_l (k := 4) pack tr hw
    exact ⟨v, inV, pack, (cut (inV 1)).mp h, cert⟩
  · rintro ⟨v, inV, pack, h, cert⟩
    exact ⟨v, fun j => hV (v j) (inV j), pack, (cut (inV 1)).mpr h, cert⟩

/- 段内最小性只量化 V 的元素；并不给微步 V 假设元组封闭。 -/
variable (k : M.Models KP) in
set_predicate Dj_amen_min_d / dj_amen_min_m (E V S u a i s x) in M using k, k.1 :=
  ⟪∃ w ∈ V, dj_amen_pack(E, V, u, a, i, s, w) ∧
    (∀ y ∈ V, rd_entry0_sat_l(y, w, S) → ¬ dj_amen_pack(E, V, u, a, i, s, y)) ∧
    ∃ t ∈ w, ∃ q ∈ t, kpair0_sat_l(w, x, q)⟫

theoremₛ dj_amen_min_delta_l {d} (E V S u a i s x : Term d) :
    (dj_amen_min_m E V S u a i s x).IsDelta0 :=
  .existsMem _ (.conj (dj_amen_pack_delta_l ..)
    (.conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (dj_amen_pack_delta_l ..))))
      (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))

/-- 在秩序初段验证成功恰好等价于全域的规范记录落在该初段内。 -/
theoremₛ dj_amen_segment_l (Z : M.Models ZF) {A B C α β L u a i s x}
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α C)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L) (amen : Ra_closed_d B C) :
    Ra_sw_val_d (ZF.modelsKP Z) B C L u a i s x ↔
      ∃ V S E : {z // M.mem z C}, (∃ γ, M.IsOrdinal γ ∧ Ra_order_value_d A γ V.val S.val) ∧
        Ra_cut_d B V.val E.val ∧ Dj_amen_min_d (ZF.modelsKP Z) E.val V.val S.val u a i s x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have trace {γ V S E} (og : M.IsOrdinal γ) (seg : Ra_order_value_d A γ V S)
      (vc : M.mem V C) (cut : Ra_cut_d B V E) w (wv : M.mem w V) :
      Dj_amen_pack_d k B C u a i s w ↔ Dj_amen_pack_d k E V u a i s w :=
    dj_amen_pack_trace_l k (ra_order_coherence_l K og seg).1
      (ra_order_inside_l K og ob seg ord vc).1 wv
      (fun y hy => (((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)).symm)
  constructor
  · rintro ⟨w,wc,yes,least,val⟩
    obtain_dep ⟨γ,V,vc,S,og,hv,wv⟩ := ja_order_cover_l Z oa lx wc
    obtain_dep ⟨E,cut⟩ := ra_cut_exists_l k B V
    have sc := (ja_order_seg_cert_l Z oa lx vc (B := A) (fun _ _ => Iff.rfl)).mpr ⟨γ,og,hv⟩
    obtain ⟨b,p,T,D,_,cert⟩ := sc
    have sC := (cert.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
    refine ⟨⟨V,vc⟩,⟨S,sC⟩,⟨E,amen.2 V vc E cut⟩,⟨γ,og,hv⟩,cut,⟨w,wv,(trace og hv vc cut w wv).mp yes,?_,val⟩⟩
    intro t tv lt pos
    exact least t (((ra_order_inside_l K og ob hv ord vc).2 t w wv).mpr ⟨tv,lt⟩)
      ((trace og hv vc cut t tv).mpr pos)
  · rintro ⟨V,S,E,⟨γ,og,hv⟩,cut,check⟩
    obtain_dep ⟨w,wv,yes,least,val⟩ := check
    have init := ra_order_inside_l K og ob hv ord V.property
    refine ⟨w,init.1 w wv,(trace og hv V.property cut w wv).mpr yes,?_,val⟩
    intro t lt pos
    obtain ⟨tv,sv⟩ := (init.2 t w wv).mp lt
    exact least t tv sv ((trace og hv V.property cut t tv).mp pos)

/-- 固定原良序后，以最早的完整五项记录而非最早的裸输出选值。 -/
theoremₛ dj_amen_value_l (Z : M.Models ZF) {ω A B C α β c R L n F r u a i s}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α C)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (amen : Ra_closed_d B C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (uc : M.mem u C) (ac : M.mem a C) (iw : M.mem i ω) :
    let P := Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a i s
    let Q := Ra_sw_val_d (ZF.modelsKP Z) B C L u a i s
    (∀ x : {y // M.mem y C}, Q x.val → P x.val) ∧
      ((∃ x : {y // M.mem y C}, P x.val) → ∃ x : {y // M.mem y C}, Q x.val ∧
        ∀ y : {z // M.mem z C}, Q y.val → y = x) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa lx).1
  have wo := (ra_order_coherence_l K ob ord).2.1
  have truth_at (x : {y // M.mem y C}) := dj_amen_cert_l Z hw oa lx hs amen ha ac uc iw x.property (s := s)
  constructor
  · rintro x ⟨w,_,⟨v,inside,tag,cut,cert⟩,_,⟨_,_,_,_,out⟩⟩
    obtain ⟨_,pair,_⟩ := tag
    have eq := (kpair_injective_l M pair out).1
    exact (truth_at x).mpr ⟨⟨v 1,inside 1⟩,⟨v 2,inside 2⟩,⟨v 3,inside 3⟩,⟨v 4,inside 4⟩,cut,
      (show Ra_swc_d k x.val (v 1) (v 2) (v 3) (v 4) u a i s from eq ▸ cert)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨U,D,S,W,cut,cert⟩ := (truth_at x).mp hx
    let v : Fin 5 → {y // M.mem y C} := fun j => [x,U,D,S,W].get j
    obtain_dep ⟨w,tag⟩ := rt_tuple_exists_l k (fun j => (v j).val)
    let Q := Dj_amen_pack_d k B C u a i s
    have check : Q w := ⟨_,fun j => (v j).property,tag,cut,cert⟩
    obtainₛ E, mem := ⟪t ∈ C | dj_amen_pack(B, C, u, a, i, s, t)⟫
    obtain_dep ⟨p, hp, least⟩ := wo.least E (fun t ht => ((mem t).mp ht).1)
      ⟨w, (mem w).mpr ⟨rd_tuple_mem_l k cl tag (fun j => (v j).property), check⟩⟩
    obtain ⟨pC, pQ⟩ := (mem p).mp hp
    have strict t (ht : Rd_entry_d t p L) (tQ : Q t) : False := by
      have cert := tQ
      obtain ⟨z, inC, pack, _, _⟩ := cert
      have tC := rd_tuple_mem_l k cl pack inC
      rcases (least t ((mem t).mpr ⟨tC, tQ⟩)).imp_left (k.1.eq_of_same_members p t) with e | lt
      · exact wo.linear.2.1.1 t tC (e ▸ ht)
      · exact wo.linear.2.1.1 t tC (wo.linear.2.1.2 t tC p pC t tC ht lt)
    have cert := pQ
    obtain ⟨z, inC, pack, _, _⟩ := cert
    let y : {y // M.mem y C} := ⟨z 0, inC 0⟩

    have first : ∃ t, M.mem t p ∧ ∃ q, M.mem q t ∧ KPair_d M p y.val q := by
      obtain ⟨q,pair,_⟩ := pack
      obtain_dep ⟨t,tp,qt⟩ := (kpair_union_l M pair q).mpr (.inr rfl)
      exact ⟨t,tp,q,qt,pair⟩
    have val : Ra_sw_val_d k B C L u a i s y.val := ⟨p,pC,pQ,strict,first⟩
    exact ⟨y,val,fun _ h => Subtype.ext (Ra_sw_val_d.unique_l h val wo)⟩

end YesMetaZFC.SetTheory.InnerModel
