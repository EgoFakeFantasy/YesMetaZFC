import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureExternalWF
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderTests

/-! # 任意历史尾段上的长扩张良基性

重编号读回原转移图，起点有内部可数交即可。每一张内部关系表可以
使用不同的历史，也无需把外部代表前移到原鼠。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X δ Y α : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 对迭代图本身，在全部真实 K 代表上直接用初始层可数交证明良基性。 -/
theoremₛ Dj_history_d.long_wf_l {U L Q G K V o c R a b W d P f}
    (h : Dj_history_d k κ X U α L Q G K V) (hw : M.IsOmega ω)
    (zero : ∀ z, ¬ M.mem z o) (so : Dj_at_d Q K V o κ X U c R)
    (sa : Dj_at_d Q K V a b Y W d P) (oa : It_map_d G o a f)
    (cc : Dj_cc_d ω κ U) : Dj_long_wf_d k ω κ f b := by
  intro A H D E _ _ _ sp prod edge
  have sample := (h.stages o κ X U c R so).1.sample_l C hw cc
  apply h.external_wf_l C hw zero so sa oa sample prod (fun g gh => ((sp g).mp gh).1)
  intro p q pq g ξ g' η left right
  obtain_dep ⟨pd,qd,_,_,_,_,B,N,tag,tag',bn,xy,all⟩ := (edge p q).mp pq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M left tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M right tag'
  obtain_dep ⟨u,uh,_,_,pu⟩ := (prod p).mp pd
  obtain_dep ⟨v,vh,_,_,qv⟩ := (prod q).mp qd
  have fg : Fn0_d κ A g := (kpair_injective_l M pu left).1 ▸ ((sp u).mp uh).1
  have fg' : Fn0_d κ A g' := (kpair_injective_l M qv right).1 ▸ ((sp v).mp vh).1
  exact ⟨B,N,bn,xy,fun i l x y ix ly il =>
    (dj_apply_iff_l fg fg' ix ly M.mem).mp (all i (fg.bound_l ix).1 l (fg'.bound_l ly).1 il)⟩

section
variable {D A U L Q G K V i c R j W d P B f : M.Domain}
variable (h : Dj_history_d k D A U α L Q G K V)
  (hw : M.IsOmega ω) (si : Dj_at_d Q K V i κ X B c R)
include h hw si

/-- 起点不必是原鼠的零层，目标也无须是历史的末点。 -/
theoremₛ Dj_history_d.middle_wf_l (sj : Dj_at_d Q K V j δ Y W d P)
    (ij : It_map_d G i j f) (cc : Dj_cc_d ω κ B) : Dj_long_wf_d k ω κ f δ := by
  obtain_dep ⟨β,e,r⟩ := ot_reindex_exists_l Z I (δ := i) h.diagram.order.ordinal
  obtain_dep ⟨v,vj⟩ := (r.range j).mpr
    ⟨(h.index_domain j).mpr ⟨δ,sj.1⟩,h.diagram.order.forward i j (h.diagram.map_bound_l ij)⟩
  obtain_dep ⟨l',q',g',b',u',hist,m⟩ := h.tail_l Z r si
  obtainₛ o, zero := ⟪∅[M]⟫
  have ho := r.ordinal.empty_mem_of_nonempty k ⟨v,r.inject.1.input_mem_of_pairMember vj⟩ zero
  obtain_dep ⟨i',_,oi⟩ := r.inject.1.2.2 o ho
  have eq := r.root_l ((h.index_domain i).mpr ⟨κ,si.1⟩) zero oi
  subst i'
  exact hist.long_wf_l C hw zero ((m.at_l oi).mpr si) ((m.at_l vj).mpr sj)
    ((m.maps o v i j f oi vj).mpr ij) cc

end

/-- 每一条内部表只需其像全部出现在同一实际箭头的值域。
两图不同，甚至源模型、目标模型都不必是同一集合。 -/
theoremₛ Dj_frame_d.history_tests_wf_l {j} (hw : M.IsOmega ω) (s : Dj_frame_d k κ X δ Y j)
    (ck : Dj_core_d k ω κ) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (loc : ∀ T, Fn0_d ω X T →
      ∃ D Z₀ U α L Q G H V i A W c R j₁ B W' d P f,
        Dj_history_d k D Z₀ U α L Q G H V ∧ Dj_at_d Q H V i κ A W c R ∧
        Dj_at_d Q H V j₁ δ B W' d P ∧ It_map_d G i j₁ f ∧ Dj_cc_d ω κ W ∧
        ∀ n E, Rd_entry_d n E T → ∀ S, Rd_entry_d E S j → ∃ x, Rd_entry_d x S f) :
    Dj_long_wf_d k ω κ j δ := by
  obtainₛ Q,sq := ⟪κ ×ₖ κ⟫
  apply s.same_tests_wf_l C hw sq ck
  intro T fn cut
  obtain_dep ⟨D,Z₀,U,α,L,Q',G,H,V,i,A,W,c,R,j₁,B,W',d,P,f,h,si,sj,ij,cc,hit⟩ := loc T fn
  obtain_dep ⟨_,_,base⟩ := h.base_l Z si sj ij
  refine ⟨f,h.middle_wf_l C hw si sj ij cc,?_⟩
  intro n E ne S es
  exact s.recover_test_l Z (base.frame_l Z) fix (fun _ ik => h.fixed_l Z ij si.1 ik)
    sq (cut n E ne) es (hit n E ne S es)

end YesMetaZFC.SetTheory.InnerModel
