import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenMaster
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportReduct

/-! # 将任意两份内部有限序数支持合成一个查询的参数

外部归纳只用于给定式的前缀长度和槽数。支持本身的大小是模型内的自然数。
打包和回读均使用原来的 Ra_np_d；既要知道配出唯一的码，也要知道从任意
合法码读回的两个分量不变。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

private theoremₛ dj_nq_prefix_l {m} {φ : Formula 1 m} (h : Pr_sigma1_d φ) :
    ∀ {d t : Nat} (e : d+t = m), ∃ (n : Nat) (ψ : Formula 1 (d+n)), Pr_delta_d ψ ∧
      rt_exists_m t (cast (congrArg (Formula 1) e.symm) φ) = rt_exists_m n ψ := by
  induction h with
  | @bounded m φ a =>
    intro d t e
    subst m
    exact ⟨t,φ,a,rfl⟩
  | @existsE m φ _ ih =>
    intro d t e
    subst m
    exact ih (d := d) (t := t+1) rfl

theoremₛ Pr_sigma1_d.support_body_l {m} {φ : Formula 1 m} (h : Pr_sigma1_d φ)
    (c : φ.FreeClosed) :
    ∃ (n : Nat) (ψ : Formula 1 (m+n)), Pr_delta_d ψ ∧ ψ.FreeClosed ∧ φ = rt_exists_m n ψ := by
  obtain ⟨n,ψ,a,e⟩ := dj_nq_prefix_l h (d := m) (t := 0) rfl
  change φ = rt_exists_m n ψ at e
  exact ⟨n,ψ,a,(rt_exists_closed_l _).mp (e ▸ c),e⟩

variable {M : Structure.{u}} {ω A C c R : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : Spred_d I c C A R) (tr : M.TransitiveSet C)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
local_alias "D" => {z // M.mem z C}

include tr in
theoremₛ dj_support_turn_l (hw : M.IsOmega ω)
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (ρ : Env N n) (P Q U S : D), Ra_np_d U.val P.val Q.val S.val →
        (Formula.satisfies (ρ.push S) ψ ↔ Formula.satisfies ((ρ.push Q).push P) φ) := by
  let σ : Fin (n+2) → Fin (n+4) := Fin.cases 1 (Fin.cases 2 (fun i => i.succ.succ.succ.succ))
  let g := fun i => Term.bound (σ i)
  let a := ra_np_m (.newest : Term (n+4)) (.bound 1) (.bound 2) (.bound 3)
  have da : a.IsDelta0 := ra_np_delta_l ..
  have ca : a.FreeClosed := ra_np_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  obtain ⟨r,dr,cr,read⟩ := pr_s1_guard_l.{u} (.pure da) (pr_base_closed_l a ca)
    (hp.bind_l g) ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) φ).mpr cp)
  refine ⟨.existsE (.existsE (.existsE r)),.existsE (.existsE (.existsE dr)),cr,
    fun ρ P Q U S pair => ?_⟩
  have law (Q' P' U' : D) :
      Formula.satisfies ((((ρ.push S).push Q').push P').push U') r ↔
      Ra_np_d U'.val P'.val Q'.val S.val ∧ Formula.satisfies ((ρ.push Q').push P') φ := by
    refine (read _).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k src tr _ _ da]
      exact ra_np_sat_l k ..
    · refine (Formula.satisfies_rename _ σ φ).trans (Formula.closed_env_l φ cp ?_)
      exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨Q',P',U',yes⟩
    obtain ⟨tag,v⟩ := (law Q' P' U').mp yes
    obtain ⟨e,f⟩ := tag.unique_l Z hw pair
    have hu : P' = P := Subtype.ext e
    have hv : Q' = Q := Subtype.ext f
    exact hu ▸ hv ▸ v
  · exact fun v => ⟨Q,P,U,(law _ _ _).mpr ⟨pair,v⟩⟩

include tr in
theoremₛ dj_support_query_l : Dj_query_d N (n := 4)
    (fun y => Ra_np_d (y 0).val (y 1).val (y 2).val (y 3).val) := by
  let a := ra_np_m (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have d : a.IsDelta0 := ra_np_delta_l ..
  have ca : a.FreeClosed := ra_np_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  refine ⟨4,pr_base_m a,Sum.inl,.bounded (.pure d),pr_base_closed_l a ca,fun x => ?_⟩
  rw [pr_base_sat_l I k src tr _ _ d]
  exact ra_np_sat_l k ..

end YesMetaZFC.SetTheory.InnerModel

/-! ## 支持合并的低层量词

把一项低层查询升成输入数多一的查询。除了公开的两个支持外，只量化
旧归约中的辅助集和合并支持。唯一性保证不要对不同合并码重复假设读值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A C c R : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : Spred_d I c C A R) (tr : M.TransitiveSet C)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
local_alias "D" => {z // M.mem z C}

include tr in
theoremₛ dj_support_lower_l (hw : M.IsOmega ω)
    {n} {T : (Fin (n+1) → D) → Prop} (h : Dj_query_d N T) :
    ∃ W : (Fin (n+2) → D) → Prop, Dj_query_d N W ∧
      ∀ (x : Fin (n+2) → D) (U S : D), Ra_np_d U.val (x 0).val (x 1).val S.val →
        (W x ↔ T (Fin.cases S (fun i => x i.succ.succ))) := by
  let σ : Fin 4 → Fin (n+4) := fun j => ([0,2,3,1] : List (Fin (n+4))).get j
  let τ : Fin (n+1) → Fin (n+4) := Fin.cases 1 (fun i => i.succ.succ.succ.succ)
  let W := fun x : Fin (n+2) → D => ∃ S U : D,
    Ra_np_d U.val (x 0).val (x 1).val S.val ∧ T (Fin.cases S (fun i => x i.succ.succ))
  refine ⟨W,?_,fun x U S pair => ?_⟩
  · have t := ((dj_support_query_l Z src tr).rename_l σ).conj_l (h.rename_l τ)
    refine t.exists_l.exists_l.iff_l fun x => exists_congr fun S => exists_congr fun U =>
      and_congr Iff.rfl ?_
    exact Iff.of_eq (congrArg T (funext (Fin.cases rfl (fun _ => rfl))))
  · constructor
    · rintro ⟨S',U',tag,yes⟩
      have eq : S' = S := Subtype.ext (tag.code_unique_l Z hw pair)
      exact eq ▸ yes
    · exact fun yes => ⟨S,U,pair,yes⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 固定的任意多元查询通过一次主码逐行读取

这里 n 是正在转译的公式的外部槽数，模型内每份有限序数集的大小完全任意。
不承诺返回统一的内部量词消去；对给定公式的两个符号分别产生归约上的 Σ₁ 式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

def dj_support_env {N : Structure.{u}} {n} (p : N.Domain) (x : Fin n → N.Domain) :
    Env N (n+1) := ⟨Fin.lastCases p x,fun _ => p⟩

theoremₛ dj_support_cons_l {N : Structure.{u}} {n} (p y : N.Domain) (x : Fin n → N.Domain) :
    (dj_support_env (N := N) p (Fin.cases y x)).bound = ((dj_support_env p x).push y).bound := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.lastCases (motive := fun _ => N.Domain) p (Fin.cases y x) (Fin.last (n+1)) =
      Fin.lastCases (motive := fun _ => N.Domain) p x (Fin.last n)
    simp only [Fin.lastCases_last]
  · change Fin.lastCases (motive := fun _ => N.Domain) p (Fin.cases y x) j.castSucc =
      fin_cases (p := fun _ => N.Domain) y (Fin.lastCases p x) j.castSucc
    rw [Fin.lastCases_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · change x k = Fin.lastCases (motive := fun _ => N.Domain) p x k.castSucc
      rw [Fin.lastCases_castSucc]

variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R A' S : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C A' S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1
local_alias "D" => {z // M.mem z B}

include hw oa hC hρ in
theoremₛ Ra_r1_d.amen_rows_l {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ)
    (cp : φ.FreeClosed) (o : Bool) :
    ∃ T : (Fin (n+1) → D) → Prop, Dj_query_d L T ∧
      ∀ x : Fin (n+1) → D, (∀ i, Finite_d I ω (x i).val ∧ M.MemberSubset (x i).val ρ) →
        (T x ↔ Ra_fq_sign_d o (Formula.satisfies (dj_support_env (N := N) ⟨p,pc⟩
          (fun i => ⟨(x i).val,h.initial _ (x i).property⟩)) φ)) := by
  let inc := fun y : D => (⟨y.val,h.initial _ y.property⟩ : N.Domain)
  let u : N.Domain := ⟨p,pc⟩
  induction n with
  | zero =>
    obtain ⟨l,ψ,dψ,cψ,rfl⟩ := hp.support_body_l cp
    obtain_dep ⟨v,_,law⟩ := h.fixed_formula_l Z hw oa hC hρ hs pc dψ cψ
    let σ : Fin 8 → Fin 1 ⊕ D := Fin.cases (.inl 0) (fun i => .inr (v i))
    let T := fun x : Fin 1 → D => Formula.satisfies
      (⟨Fin.cases (x 0) v,fun _ => x 0⟩ : Env L 8) (pr_fq_m o)
    refine ⟨T,⟨8,pr_fq_m o,σ,pr_fq_sigma1_l o,pr_fq_closed_l o,fun x => ?_⟩,fun x small => ?_⟩
    · exact Formula.closed_env_l _ (pr_fq_closed_l o) (funext (Fin.cases rfl (fun _ => rfl)))
    · refine (law (x 0).property (small 0).1 (small 0).2 o).trans (ra_fq_sign_congr_l o ?_)
      apply Formula.closed_env_l _ ((rt_exists_closed_l _).mpr cψ)
      exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  | succ n ih =>
    have tr := ja_value_trans_l K hC
    have tb := ja_value_trans_l K h.level
    have low : M.MemberSubset ρ B := fun x hx => ((h.height x).mp hx).1
    have nat : M.MemberSubset ω B := fun x hx => low x (ja_pr1_omega_l Z hw oa hC hρ x hx)
    have lim := ja_pr1_limit_l Z hw oa hC (fun x hx => h.initial x (low x hx)) hρ
    obtain ⟨ψ,dψ,cψ,turn⟩ := dj_support_turn_l Z hs tr hw hp cp
    obtain ⟨T,qT,read⟩ := ih dψ cψ
    obtain ⟨W,qW,go⟩ := dj_support_lower_l Z h.model tb hw qT
    refine ⟨W,qW,fun x small => ?_⟩
    obtain_dep ⟨U,F,ub,fb,fin,fr,pair⟩ := ja_np_exists_l Z hw h.index.1 h.level lim nat low
      (x 0).property (x 1).property (small 0).1 (small 1).1 (small 0).2 (small 1).2
    let row : Fin n → D := fun i => x i.succ.succ
    let w : D := ⟨F,fb⟩
    have valid : ∀ i, Finite_d I ω (Fin.cases (motive := fun _ => D) w row i).val ∧
        M.MemberSubset (Fin.cases (motive := fun _ => D) w row i).val ρ :=
      Fin.cases ⟨fin,fr⟩ (fun i => small i.succ.succ)
    refine (go x ⟨U,ub⟩ w pair).trans ((read _ valid).trans (ra_fq_sign_congr_l o ?_))
    let ξ : Env N (n+1) := dj_support_env u (fun i => inc (row i))
    refine Iff.trans (Formula.closed_env_l _ cψ ?_) ((turn ξ (inc (x 0)) (inc (x 1))
      (inc ⟨U,ub⟩) (inc w) pair).trans (Formula.closed_env_l _ cp ?_))
    · refine Eq.trans ?_ (dj_support_cons_l (N := N) u (inc w) (fun i => inc (row i)))
      exact congrArg (fun v => (dj_support_env (N := N) u v).bound)
        (funext (Fin.cases rfl (fun _ => rfl)))
    · have a := dj_support_cons_l (N := N) u (inc (x 0))
        (Fin.cases (inc (x 1)) (fun i => inc (row i)))
      have b := dj_support_cons_l (N := N) u (inc (x 1)) (fun i => inc (row i))
      refine Eq.symm (Eq.trans ?_ (Eq.trans a ?_))
      · exact congrArg (fun v => (dj_support_env (N := N) u v).bound)
          (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
      exact congrArg (fin_cases (p := fun _ => N.Domain) (inc (x 0))) b

end YesMetaZFC.SetTheory.InnerModel
