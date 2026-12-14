import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSupportRows

/-! # 用有限任意多个低名替换高层参数

只在实际单值的槽上使用唯一性；同一个三元读式在其它槽可无值或多值。
替换先保留完整的高层语义，不在此处把原层的谓词当作主码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

theoremₛ dj_support_and_l {n} {φ ψ : Formula 1 n}
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) (hg : Pr_sigma1_d ψ) (cg : ψ.FreeClosed) :
    ∃ θ : Formula 1 n, Pr_sigma1_d θ ∧ θ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ θ ↔
        Formula.satisfies ρ φ ∧ Formula.satisfies ρ ψ := by
  induction hf with
  | bounded h => exact pr_s1_guard_l h cf hg cg
  | @existsE n φ h ih =>
    obtain ⟨θ,d,c,read⟩ := ih cf (ψ := ψ.weaken) (hg.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken ψ).mpr cg)
    refine ⟨.existsE θ,.existsE d,c,fun ρ => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have eq x : Formula.satisfies (ρ.push x) θ ↔ Formula.satisfies (ρ.push x) φ ∧
        Formula.satisfies ρ ψ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    exact ⟨fun ⟨x,hx⟩ => let a := (eq x).mp hx; ⟨⟨x,a.1⟩,a.2⟩,
      fun ⟨⟨x,hx⟩,hy⟩ => ⟨x,(eq x).mpr ⟨hx,hy⟩⟩⟩


variable {N : Structure.{u}} {n : Nat}

/-- 三槽关系，依次为值、名、固定参数。 -/
def Dj_read_name_d (N : Structure.{u}) (σ : Formula 1 3) (p t y : N.Domain) : Prop :=
  Formula.satisfies (⟨Fin.cases y (Fin.cases t (fun _ => p)),fun _ => p⟩ : Env N 3) σ

private theoremₛ dj_name_turn_l {σ : Formula 1 3} (hs : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (i : Fin n) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (p : N.Domain) (t x : Fin n → N.Domain),
        (∀ y, Dj_read_name_d N σ p (t i) y ↔ y = x i) →
        (∀ j, j ≠ i → t j = x j) →
        (Formula.satisfies (dj_support_env (N := N) p t) ψ ↔
          Formula.satisfies (dj_support_env (N := N) p x) φ) := by
  let f : Fin 3 → Fin (n+2) :=
    Fin.cases 0 (Fin.cases i.castSucc.succ (fun _ => (Fin.last n).succ))
  let g : Fin (n+1) → Fin (n+2) := fun j => if j = i.castSucc then 0 else j.succ
  have a := hs.bind_l (fun j => Term.bound (f j))
  have b := hp.bind_l (fun j => Term.bound (g j))
  have ca := (Definitional.Formula.freeClosed_bind_iff_of_closed
    (fun j => Term.bound (f j)) (fun _ => rfl) σ).mpr cs
  have cb := (Definitional.Formula.freeClosed_bind_iff_of_closed
    (fun j => Term.bound (g j)) (fun _ => rfl) φ).mpr cp
  obtain ⟨χ,h,c,law⟩ := dj_support_and_l.{u} a ca b cb
  refine ⟨.existsE χ,.existsE h,c,fun p t x uniq same => ?_⟩
  let ξ := dj_support_env (N := N) p t
  have fst (y : N.Domain) : Formula.satisfies (ξ.push y)
      (σ.rename f) ↔ y = x i := by
    refine (Formula.satisfies_rename _ f σ).trans ((Formula.closed_env_l σ cs ?_).trans (uniq y))
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k
    · change Fin.lastCases (motive := fun _ => N.Domain) p t i.castSucc = t i
      exact Fin.lastCases_castSucc ..
    · change Fin.lastCases (motive := fun _ => N.Domain) p t (Fin.last n) = p
      exact Fin.lastCases_last ..
  have snd : Formula.satisfies (ξ.push (x i)) (φ.rename g) ↔
      Formula.satisfies (dj_support_env (N := N) p x) φ := by
    refine (Formula.satisfies_rename _ g φ).trans (Formula.closed_env_l φ cp ?_)
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have ne : Fin.last n ≠ i.castSucc :=
        fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val e.symm)
      simp only [g,Env.reindex,Function.comp_apply,ne,ite_false,ξ,dj_support_env,
        Env.push,fin_cases_succ,Fin.lastCases_last]
    · by_cases e : k = i
      · subst k
        simp only [g,Env.reindex,Function.comp_apply,ite_true,ξ,dj_support_env,
          Env.push,fin_cases_zero,Fin.lastCases_castSucc]
      have ne : k.castSucc ≠ i.castSucc := fun eq => e (Fin.ext (congrArg (fun z : Fin (n+1) => z.val) eq))
      simp only [g,Env.reindex,Function.comp_apply,ne,ite_false,ξ,dj_support_env,
        Env.push,fin_cases_succ,Fin.lastCases_castSucc,same k e]
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨y,hy⟩ => by
      obtain ⟨a₀,b₀⟩ := (law _).mp hy
      obtain rfl := (fst y).mp a₀
      exact snd.mp b₀,
    fun hh => ⟨x i,(law _).mpr ⟨(fst _).mpr rfl,snd.mpr hh⟩⟩⟩

private theoremₛ dj_name_list_l {σ : Formula 1 3} (hs : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (l : List (Fin n)) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (p : N.Domain) (t x : Fin n → N.Domain),
        (∀ i, i ∈ l → ∀ y, Dj_read_name_d N σ p (t i) y ↔ y = x i) →
        (∀ j, j ∉ l → t j = x j) →
        (Formula.satisfies (dj_support_env (N := N) p t) ψ ↔
          Formula.satisfies (dj_support_env (N := N) p x) φ) := by
  induction l with
  | nil =>
    refine ⟨φ,hp,cp,fun p t x _ same => ?_⟩
    obtain rfl := funext (fun i => same i (by simp))
    exact Iff.rfl
  | cons i l ih =>
    obtain ⟨θ,d,c,law⟩ := ih
    by_cases a : i ∈ l
    · exact ⟨θ,d,c,fun p t x uniq same => law p t x
        (fun j e => uniq j (List.mem_cons_of_mem _ e))
        (fun j e => same j (by simp only [List.mem_cons]; exact fun v => v.elim (fun b => e (b.symm ▸ a)) e))⟩
    obtain ⟨ψ,r,s,turn⟩ := dj_name_turn_l (N := N) hs cs d c i
    refine ⟨ψ,r,s,fun p t x uniq same => ?_⟩
    let z (j : Fin n) := if j = i then x j else t j
    refine (turn p t z ?_ (fun j ne => (ite_eq_right ne).symm)).trans (law p z x ?_ ?_)
    · simpa only [z,ite_true] using uniq i (List.mem_cons_self ..)
    · intro j e
      have ne : j ≠ i := fun b => a (b ▸ e)
      simp only [z,ne,ite_false]
      exact uniq j (List.mem_cons_of_mem _ e)
    · intro j e
      by_cases b : j = i
      · exact ite_eq_left b
      exact (ite_eq_right b).trans (same j (by simp [b,e]))

/-- 逐槽换名，不枚举或截断内模型的有限集合。 -/
theoremₛ dj_name_subst_l {σ : Formula 1 3} (hs : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (p : N.Domain) (t x : Fin n → N.Domain),
        (∀ i y, Dj_read_name_d N σ p (t i) y ↔ y = x i) →
        (Formula.satisfies (dj_support_env (N := N) p t) ψ ↔
          Formula.satisfies (dj_support_env (N := N) p x) φ) := by
  obtain ⟨ψ,d,c,law⟩ := dj_name_list_l (N := N) hs cs hp cp (List.finRange n)
  exact ⟨ψ,d,c,fun p t x uniq => law p t x (fun i _ => uniq i)
    (fun j h => False.elim (h (by simp)))⟩

/-- 将查询表写成前 n 个槽全部输入、其余 d 个槽全为固定参数的公式。 -/
theoremₛ Dj_query_d.front_l {P : (Fin n → N.Domain) → Prop} (h : Dj_query_d N P) :
    ∃ (d : Nat) (ψ : Formula 1 (n+d)) (τ : Fin d → N.Domain),
      Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧ ∀ x : Fin n → N.Domain,
        Formula.satisfies (⟨Fin.addCases x τ,fun _ => Classical.choice N.nonempty⟩ :
          Env N (n+d)) ψ ↔ P x := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  let b (j : Fin d) := Sum.elim (Fin.castAdd d) (fun _ => Fin.natAdd n j) (σ j)
  let τ (j : Fin d) := Sum.elim (fun _ => Classical.choice N.nonempty) id (σ j)
  refine ⟨d,φ.rename b,τ,hp.bind_l (fun j => Term.bound (b j)),
    (Definitional.Formula.freeClosed_bind_iff_of_closed
      (fun j => Term.bound (b j)) (fun _ => rfl) φ).mpr cp,fun x => ?_⟩
  refine (Formula.satisfies_rename _ b φ).trans ((Formula.closed_env_l φ cp ?_).trans (read x))
  funext j
  dsimp only [Env.reindex,Function.comp_apply,b]
  cases w : σ j with
  | inl i => exact Fin.addCases_left ..
  | inr a =>
    change Fin.addCases x τ (Fin.natAdd n j) = a
    rw [Fin.addCases_right]
    simp only [τ,w,Sum.elim_inr,id_eq]

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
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
/-- 在单值有限名上代回任意有限个上层参数；真假两侧都由下层 Σ₁ 查询。 -/
theoremₛ Ra_r1_d.names_rows_l {n} {σ : Formula 1 3} (ds : Pr_sigma1_d σ)
    (cs : σ.FreeClosed) {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ)
    (cp : φ.FreeClosed) (o : Bool) :
    ∃ T : (Fin (n+1) → D) → Prop, Dj_query_d L T ∧
      ∀ (x : Fin (n+1) → D) (y : Fin (n+1) → N.Domain),
        (∀ i, Finite_d I ω (x i).val ∧ M.MemberSubset (x i).val ρ) →
        (∀ i z, Dj_read_name_d N σ ⟨p,pc⟩
          ⟨(x i).val,h.initial _ (x i).property⟩ z ↔ z = y i) →
        (T x ↔ Ra_fq_sign_d o (Formula.satisfies
          (⟨y,fun _ => ⟨p,pc⟩⟩ : Env N (n+1)) φ)) := by
  let f : Fin (n+1) → Fin (n+2) := Fin.castSucc
  have c := (Definitional.Formula.freeClosed_bind_iff_of_closed
    (fun i => Term.bound (f i)) (fun _ => rfl) φ).mpr cp
  obtain ⟨ψ,d,e,turn⟩ := dj_name_subst_l (N := N) ds cs
    (hp.bind_l (fun i => Term.bound (f i))) c
  obtain ⟨T,qT,law⟩ := h.amen_rows_l Z hw oa hC hρ hs pc d e o
  refine ⟨T,qT,fun x y sml uniq => (law _ sml).trans (ra_fq_sign_congr_l o ?_)⟩
  refine (turn _ _ y uniq).trans ((Formula.satisfies_rename _ f φ).trans
    (Formula.closed_env_l φ cp ?_))
  funext i
  change Fin.lastCases (motive := fun _ => N.Domain) ⟨p,pc⟩ y i.castSucc = y i
  exact Fin.lastCases_castSucc ..

end YesMetaZFC.SetTheory.InnerModel
