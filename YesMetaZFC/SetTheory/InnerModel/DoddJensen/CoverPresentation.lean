import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameDomain

/-! # 低层以有效域和读名图呈现高层

域、图、满射均指任意 M 内的实际集合或对应关系；只在搬运给定公式的
外部槽时使用 Fin。有效性由低层自身的 Σ₁ 查询识别，故函数字典可复合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}
variable {ω B d Q R C c P S D G : M.Domain}

/-- 每个低名只对应一个值；不同的名可以具有相同的值。读式只须在
有效名上正确；真假两个方向均可取下层 Σ₁ 查询。 -/
structure Dj_names_d (k : M.Models KP) (ω : M.Domain)
    (low : Spred_d (kp_pair_l k) d B Q R) (high : Spred_d (kp_pair_l k) c C P S)
    (D G : M.Domain) : Prop where
  domain : Dj_core_d k ω D
  graph : Dj_core_d k ω G
  sub : M.MemberSubset D B
  fn : Fn0_d D C G
  onto : ∀ y, M.mem y C → ∃ x, M.mem x D ∧ Rd_entry_d x y G
  legal : Dj_query_d (smdl_structure_l (kp_pair_l k) (R := R) low.1.2.1)
    (n := 1) (fun x => M.mem (x 0).val D)
  read : ∀ {n} {F : (Fin n → {y // M.mem y C}) → Prop},
    Dj_query_d (smdl_structure_l (kp_pair_l k) (R := S) high.1.2.1) F →
    ∀ o, ∃ T : (Fin n → {x // M.mem x B}) → Prop,
      Dj_query_d (smdl_structure_l (kp_pair_l k) (R := R) low.1.2.1) T ∧
      ∀ (x : Fin n → {x // M.mem x B}) (y : Fin n → {y // M.mem y C}),
        (∀ i, M.mem (x i).val D ∧ Rd_entry_d (x i).val (y i).val G) →
        (T x ↔ Ra_fq_sign_d o (F y))

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R P S D G : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C P S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1

include hw oa hC hρ in
/-- 静态参数也用同一图读回；不要求高层公式只有一枚静态参数。 -/
theoremₛ Ra_r1_d.names_l {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    (cd : Dj_core_d k ω D) (cg : Dj_core_d k ω G)
    (sub : M.MemberSubset D B) (fn : Fn0_d D C G)
    (onto : ∀ y, M.mem y C → ∃ x, M.mem x D ∧ Rd_entry_d x y G)
    (legal : Dj_query_d L (n := 1) (fun x => M.mem (x 0).val D))
    (small : ∀ x, M.mem x D → Finite_d I ω x ∧ M.MemberSubset x ρ)
    (read : ∀ (x : L.Domain) (y : N.Domain), M.mem x.val D → Rd_entry_d x.val y.val G →
      ∀ z, Dj_read_name_d N σ ⟨p,pc⟩ ⟨x.val,h.initial _ x.property⟩ z ↔ z = y) :
    Dj_names_d k ω h.model hs D G := by
  refine ⟨cd,cg,sub,fn,onto,legal,?_⟩
  intro n F qF o
  obtain ⟨m,φ,b,dp,cp,sat⟩ := qF
  let u : N.Domain := ⟨p,pc⟩
  let a : Fin (m+1) → Fin n ⊕ N.Domain := Fin.cases (.inr u) b
  have slot (i : Fin (m+1)) : ∃ r : Fin n ⊕ L.Domain,
      ∀ (x : Fin n → L.Domain) (y : Fin n → N.Domain),
        (∀ j, M.mem (x j).val D ∧ Rd_entry_d (x j).val (y j).val G) →
        M.mem (Sum.elim x id r).val D ∧
          Rd_entry_d (Sum.elim x id r).val (Sum.elim y id (a i)).val G := by
    cases a i with
    | inl j => exact ⟨.inl j,fun _ _ h₁ => h₁ j⟩
    | inr z =>
      obtain_dep ⟨r,rd,rz⟩ := onto z.val z.property
      exact ⟨.inr ⟨r,sub _ rd⟩,fun _ _ _ => ⟨rd,rz⟩⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice slot
  obtain ⟨T,qT,law⟩ := h.names_rows_l Z hw oa hC hρ hs pc ds cs
    (dp.bind_l (fun i => Term.bound i.succ)) ((Definitional.Formula.freeClosed_weaken φ).mpr cp) o
  refine ⟨_,qT.arg_l r,fun x y eq => ?_⟩
  let w (i : Fin (m+1)) := Sum.elim y id (a i)
  refine (law _ w (fun i => small _ (hr i x y eq).1)
    (fun i => read _ _ (hr i x y eq).1 (hr i x y eq).2)).trans (ra_fq_sign_congr_l o ?_)
  refine (Formula.satisfies_rename _ Fin.succ φ).trans
    ((Formula.closed_env_l φ cp ?_).trans (sat y))
  rfl

end YesMetaZFC.SetTheory.InnerModel
