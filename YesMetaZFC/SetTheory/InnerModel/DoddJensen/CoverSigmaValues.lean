import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaSyntax
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaCore
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaMatrix

/-! # 把内部代表的值接入公式

先在临界序数外把代表图延伸为一个统一读式。只有在临界序数以内才使用
代表的存在唯一性。点态公式的自由参数唯一地来自前驱层，不能在层外取值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G f : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1

include hw oa lx pool in
/-- 由内部程序给出图的同一 Σ₁ 谓词（坐标 0 输入，坐标 1 输出）。 -/
theoremₛ Dj_sigma_pool_d.query_l (fg : M.mem f G) :
    ∃ Q : (Fin 2 → {v // M.mem v X}) → Prop, Dj_query_d N Q ∧
      ∀ x : Fin 2 → {v // M.mem v X}, M.mem (x 0).val κ → (Q x ↔ Rd_entry_d (x 0).val (x 1).val f) := by
  obtain_dep ⟨ρ,read⟩ := ((pool f).mp fg).2.read_l Z hw oa lx src
  refine ⟨fun x => Formula.satisfies ((ρ.push (x 0)).push (x 1)) pr_swt_m,?_,
    fun x h => (read (x 0) (x 1) h).symm⟩
  let σ : Fin 5 → Fin 2 ⊕ {v // M.mem v X} :=
    Fin.cases (.inl 1) (Fin.cases (.inl 0) (fun j => .inr (ρ.bound j)))
  refine ⟨5,pr_swt_m,σ,pr_swt_sigma1_l,pr_swt_closed_l,fun _ =>
    Formula.closed_env_l _ pr_swt_closed_l ?_⟩
  exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))

include lx in
/-- 外部有界公式在任意一组层内参数上有合法读式。 -/
theoremₛ dj_sigma_pure_l {n} {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed) :
    Dj_query_d N (n := n) (fun x =>
      Formula.satisfies (⟨fun i => (x i).val, fun _ => Classical.choice M.nonempty⟩ : Env M n) φ) := by
  refine ⟨n,pr_base_m φ,Sum.inl,.bounded (.pure hp),pr_base_closed_l φ cp,fun x => ?_⟩
  rw [pr_base_sat_l I k src (ja_value_trans_l K lx) _ _ hp]
  exact Formula.closed_env_l φ cp rfl

include hw oa lx pool in
/-- 将一组代表在指定坐标的取值同时代入同一查询；坐标可重复。 -/
theoremₛ Dj_sigma_pool_d.values_l {n m : Nat} (h : Fin n → M.Domain) (hg : ∀ j, M.mem (h j) G)
    (a : Fin n → Fin m) {P : (Fin m → {v // M.mem v X}) → (Fin n → {v // M.mem v X}) → Prop}
    (p : Dj_query_d N (n := m+n) (fun x =>
      P (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd m j)))) :
    ∃ Q : (Fin m → {v // M.mem v X}) → Prop, Dj_query_d N Q ∧
      ∀ x : Fin m → {v // M.mem v X}, (∀ j, M.mem (x (a j)).val κ) →
        (Q x ↔ ∃ y : Fin n → {v // M.mem v X}, (∀ j, Rd_entry_d (x (a j)).val (y j).val (h j)) ∧ P x y) := by
  have pull j := pool.query_l Z hw oa lx src (hg j)
  let t j := Classical.choose (pull j)
  have cert j := Classical.choose_spec (pull j)
  let arg (x : Fin m → {v // M.mem v X}) (y : Fin n → {v // M.mem v X}) j : Fin 2 → {v // M.mem v X} :=
    Fin.cases (x (a j)) (fun _ => y j)
  let W := fun x y => (∀ j, t j (arg x y j)) ∧ P x y
  refine ⟨fun x => ∃ y, W x y,Dj_query_d.rows_l (N := N) (m := m) (n := n) (P := W) ?_,fun x hx => ?_⟩
  · refine Dj_query_d.conj_l (Dj_query_d.all_l fun j => ?_) p
    let b : Fin 2 → Fin (m+n) := Fin.cases (Fin.castAdd n (a j)) (fun _ => Fin.natAdd m j)
    refine ((cert j).1.rename_l b).iff_l fun x => ?_
    exact Iff.of_eq (congrArg (t j) (funext (Fin.cases rfl (fun _ => rfl))))
  · exact exists_congr fun y => and_congr (forall_congr' fun j => (cert j).2 (arg x y j) (hx j)) Iff.rfl

include hw oa lx pool in
/-- 选择一份真代表，值满足所给查询。 -/
theoremₛ Dj_sigma_pool_d.witness_l (sub : M.MemberSubset κ X)
    {P : {v // M.mem v X} → {v // M.mem v X} → Prop}
    (p : Dj_query_d N (n := 2) (fun x => P (x 1) (x 0)))
    (all : ∀ x : {v // M.mem v X}, M.mem x.val κ → ∃ y, P x y) :
    ∃ g, M.mem g G ∧ ∀ x y : {v // M.mem v X}, Rd_entry_d x.val y.val g → P x y := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.binary_l
  obtain_dep ⟨g,gg,sel⟩ := pool.select_l Z hw oa lx src sub hp cp ρ (fun x h => by
    obtain_dep ⟨y,yes⟩ := all x h
    exact ⟨y,(read x y).mpr yes⟩)
  exact ⟨g,gg,fun x y h => (read x y).mp (sel x y h)⟩

section Gap
variable {η L Y : M.Domain} (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L α X Y)
  (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
include hw src ke wk le rel gap no

theoremₛ Ra_first_gap_d.read_query_l {P : {v // M.mem v X} → Prop}
    (p : Dj_query_d N (n := 1) (fun x => P (x 0))) :
    ∃ D, M.mem D L ∧ M.MemberSubset D κ ∧ ∀ x : {v // M.mem v X},
      M.mem x.val κ → (M.mem x.val D ↔ P x) := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.unary_l
  obtain_dep ⟨D,dl,sub,test⟩ := gap.sigma_formula_l Z hw ke wk le rel src no ke hp cp ρ
  exact ⟨D,dl,sub,fun x hx => (test x hx).trans (read x)⟩

theoremₛ Ra_first_gap_d.read_matrix_l (ll : Ja_value_d R η L) (lim : M.IsLimitOrdinal κ)
    {P : {v // M.mem v X} → {v // M.mem v X} → Prop}
    (p : Dj_query_d N (n := 2) (fun x => P (x 1) (x 0))) :
    ∃ D, M.mem D L ∧ M.IsSetRelationOn I D κ ∧ ∀ x y : {v // M.mem v X}, M.mem x.val κ →
      M.mem y.val κ → (Rd_entry_d x.val y.val D ↔ P x y) := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.binary_l
  obtain_dep ⟨D,dl,sub,test⟩ := gap.sigma_matrix_l Z hw ke wk le rel src no ll lim hp cp ρ
  exact ⟨D,dl,sub,fun x y hx hy => (test x y hx hy).trans (read x y)⟩

end Gap
end YesMetaZFC.SetTheory.InnerModel
