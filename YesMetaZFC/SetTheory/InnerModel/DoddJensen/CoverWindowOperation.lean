import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTransitive

/-! # 用独立的基良序编号另一谓词上的操作

这里沿用 Jensen/PredicateSkolemTable 的内码及其解码证明，但把次序的来源
P 与实际读值的 A 分离。唯一性只依赖次序良性，不依赖 A 的顺从性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Ra_sw_label_d.window_natural_l (Z : M.Models ZF) {ω t a i}
    (hw : M.IsOmega ω) (h : Ra_sw_label_d (ZF.modelsKP Z) ω t a i) : M.mem t ω := by
  obtain_dep ⟨iw, z, n, F, r, ht, hz, _⟩ := h
  balance [oc_pair_natural_l, sc_num_natural_l, kp_pair_l]

private theoremₛ Ra_sw_eval_d.window_unique_l (Z) {ω A P β C L q x y}
    (hw) (ob : M.IsOrdinal β) (hL : Ra_order_value_d P β C L)
    (h : Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x) (g : Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q y) :
    x = y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨t, v, a, i, s, b, u, e, ht, hl, hf, _, hx⟩ := h
  obtain_dep ⟨t', v', a', i', s', b', u', e', ht', hl', hf', _, hy⟩ := g
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ht ht'
  obtain_dep ⟨_, z, _, _, _, hz, ha, _⟩ := hl
  obtain_dep ⟨_, z', _, _, _, hz', ha', _⟩ := hl'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I Z hz hz'
  have ea := sc_num_injective_l I Z hw ha ha'
  subst a'
  obtain ⟨bw, _, hbe, fv, fs, sv, vu⟩ := hf
  obtain ⟨_, _, hbe', fv', fs', sv', vu'⟩ := hf'
  have ee := fv.2.1.eq Z.1 fv'.2.1
  subst e'
  have eb := hbe.predecessor_eq Z.1 (hw.members_areOrdinals k b bw) hbe'
  subst b'
  have eu := fv.1.2 b u u' vu vu'
  subst u'
  have incl {s₀ s₁} (f₀ : M.IsSetFunctionFromTo I s₀ b C) (f₁ : M.IsSetFunctionFromTo I s₁ b C)
      (h₀ : M.MemberSubset s₀ v) (h₁ : M.MemberSubset s₁ v) : M.MemberSubset s₀ s₁ := by
    intro p hp
    obtain_dep ⟨j, w, h⟩ := f₀.1.1 p hp
    obtain_dep ⟨w', _, p', h', hp'⟩ := f₁.2.2 j (f₀.input_mem_of_pairMember ⟨p, h, hp⟩)
    have eq := fv.1.2 j w w' ⟨p, h, h₀ p hp⟩ ⟨p', h', h₁ p' hp'⟩
    exact I.unique (eq ▸ h) h' ▸ hp'
  have es := Z.1.eq_of_same_members s s' fun p => ⟨incl fs fs' sv sv' p, incl fs' fs sv' sv p⟩
  subst s'
  exact hx.unique_l hy (ra_order_coherence_l (ZF.models_kpi_l Z) ob hL).2.1

/-- 将实际 Skolem 选值图收集成以自然规则号和内部有限实参列为输入的偏函数。 -/
theoremₛ dj_window_table_l (Z : M.Models ZF) {ω P β C L} (A : M.Domain)
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hL : Ra_order_value_d P β C L) :
    ∃ D G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D C ∧
      ∀ q x, Rd_entry_d q x G ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw C
  obtainₛ P, hP := ⟪ω × S⟫ using I
  have bound {q x} (h : Ra_sw_eval_d k ω A C L q x) : M.mem q P ∧ M.mem x C := by
    obtain_dep ⟨t, v, a, i, s, b, u, e, ht, hl, hs, xC, _⟩ := h
    exact ⟨(hP q).mpr ⟨t, hl.window_natural_l Z hw, v, (hS v).mpr ⟨e, hs.2.1, hs.2.2.2.1⟩, ht⟩, xC⟩
  obtainₛ D, dom := ⟪q ∈ P | ∃ x, ra_sw_eval_sat_l(ω, A, C, L, q, x)⟫
  obtainₛ G, fn, read := ⟪q ∈ D ↦ x ∈ C | ra_sw_eval_sat_l(ω, A, C, L, q, x)⟫ using I
  case unique => exact fun _ _ _ _ h g => h.window_unique_l Z hw ob hL g
  exact ⟨D, G, fn, fun q x => (read q x).trans
    ⟨And.right, fun h => ⟨(dom q).mpr ⟨(bound h).1, x, h⟩, h⟩⟩⟩


end YesMetaZFC.SetTheory.InnerModel
