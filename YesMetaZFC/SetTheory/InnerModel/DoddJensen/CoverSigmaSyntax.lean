import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 代表查询的合取、代入、量化

这里只操作外层公式语法。代表本身可以取模型内任意程序；
`pr_swt_m` 是固定的统一读式，不枚举模型内程序的长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

private theoremₛ dj_sigma_and_l {n} {φ ψ : Formula 1 n}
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

variable {N : Structure.{u}} {n m : Nat}

/-- 公式的每个槽是输入坐标或固定参数；由此可以复合不同参数表的查询。 -/
def Dj_query_d (N : Structure.{u}) {n : Nat} (P : (Fin n → N.Domain) → Prop) : Prop :=
  ∃ (d : Nat) (φ : Formula 1 d) (σ : Fin d → Fin n ⊕ N.Domain), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ x : Fin n → N.Domain, Formula.satisfies
      (⟨fun i => Sum.elim x id (σ i),fun _ => Classical.choice N.nonempty⟩ : Env N d) φ ↔ P x

namespace Dj_query_d
variable {P Q : (Fin n → N.Domain) → Prop}

theoremₛ iff_l (h : Dj_query_d N P) (e : ∀ x, P x ↔ Q x) : Dj_query_d N Q := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  exact ⟨d,φ,σ,hp,cp,fun x => (read x).trans (e x)⟩

theoremₛ arg_l (h : Dj_query_d N P) (s : Fin n → Fin m ⊕ N.Domain) :
    Dj_query_d N (fun x => P (fun i => Sum.elim x id (s i))) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  refine ⟨d,φ,fun i => Sum.elim s Sum.inr (σ i),hp,cp,fun x => ?_⟩
  refine Iff.trans (Formula.closed_env_l φ cp ?_) (read _)
  funext i
  dsimp
  cases σ i <;> rfl

theoremₛ rename_l (h : Dj_query_d N P) (s : Fin n → Fin m) :
    Dj_query_d N (fun x => P (fun i => x (s i))) :=
  h.arg_l (fun i => .inl (s i))

theoremₛ conj_l (h : Dj_query_d N P) (g : Dj_query_d N Q) :
    Dj_query_d N (fun x => P x ∧ Q x) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  obtain ⟨b,ψ,τ,hq,cq,test⟩ := g
  let w : Fin (a+b) → Fin n ⊕ N.Domain := Fin.addCases (motive := fun _ => Fin n ⊕ N.Domain) σ τ
  let u := fun i : Fin a => Term.bound (Fin.castAdd b i)
  let v := fun i : Fin b => Term.bound (Fin.natAdd a i)
  have cu := (Definitional.Formula.freeClosed_bind_iff_of_closed u (fun _ => rfl) φ).mpr cp
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) ψ).mpr cq
  obtain ⟨θ,d,c,run⟩ := dj_sigma_and_l.{u} (hp.bind_l u) cu (hq.bind_l v) cv
  refine ⟨a+b,θ,w,d,c,fun x => ?_⟩
  rw [run]
  apply and_congr
  · refine (Formula.satisfies_rename _ (Fin.castAdd b) φ).trans ((Formula.closed_env_l φ cp ?_).trans (read x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_left]
  · refine (Formula.satisfies_rename _ (Fin.natAdd a) ψ).trans ((Formula.closed_env_l ψ cq ?_).trans (test x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_right]

theoremₛ exists_l {U : (Fin (n+1) → N.Domain) → Prop} (h : Dj_query_d N U) :
    Dj_query_d N (fun x => ∃ y, U (Fin.cases y x)) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  let w : Fin a → Fin n ⊕ N.Domain := fun i =>
    Sum.elim (Fin.cases (Sum.inr (Classical.choice N.nonempty)) Sum.inl) Sum.inr (σ i)
  let u : Fin a → Fin (a+1) := fun i =>
    Sum.elim (Fin.cases 0 (fun _ => i.succ)) (fun _ => i.succ) (σ i)
  let v := fun i => Term.bound (u i)
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cp
  refine ⟨a,.existsE (φ.bind v),w,.existsE (hp.bind_l v),cv,fun x => ?_⟩
  rw [Formula.satisfies_exists_iff]
  refine exists_congr fun y => ?_
  refine (Formula.satisfies_rename _ u φ).trans ((Formula.closed_env_l φ cp ?_).trans (read _))
  funext i
  change (Env.push _ _).bound (u i) = Sum.elim _ _ (σ i)
  dsimp [u,Env.push,w]
  cases hs : σ i with
  | inr z =>
    change Sum.elim x id (Sum.elim _ _ (σ i)) = z
    rw [hs]
    rfl
  | inl j =>
    revert hs
    refine Fin.cases (fun _ => rfl) (fun l h => ?_) j
    change Sum.elim x id (Sum.elim _ _ (σ i)) = x l
    rw [h]
    rfl

/-- 只暴露一个输入，参数表不依赖该输入。 -/
theoremₛ unary_l {P : (Fin 1 → N.Domain) → Prop} (h : Dj_query_d N P) :
    ∃ (d : Nat) (φ : Formula 1 (d+1)) (ρ : Env N d), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ x, Formula.satisfies (ρ.push x) φ ↔ P (fun _ => x) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  let a := Classical.choice N.nonempty
  let ρ : Env N d := ⟨fun i => Sum.elim (fun _ => a) id (σ i),fun _ => a⟩
  let u : Fin d → Fin (d+1) := fun i => Sum.elim (fun _ => 0) (fun _ => i.succ) (σ i)
  let v := fun i => Term.bound (u i)
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cp
  refine ⟨d,φ.bind v,ρ,hp.bind_l v,cv,fun x => ?_⟩
  refine (Formula.satisfies_rename _ u φ).trans ((Formula.closed_env_l φ cp ?_).trans (read _))
  funext i
  change (ρ.push x).bound (u i) = Sum.elim _ _ (σ i)
  dsimp [ρ,u,Env.push]
  cases hs : σ i with
  | inl => rfl
  | inr z =>
    change Sum.elim (fun _ => a) id (σ i) = z
    rw [hs]
    rfl

/-- 输出放在最新槽，输入在次新槽。 -/
theoremₛ binary_l {P : (Fin 2 → N.Domain) → Prop} (h : Dj_query_d N P) :
    ∃ (d : Nat) (φ : Formula 1 (d+2)) (ρ : Env N d), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ x y, Formula.satisfies ((ρ.push x).push y) φ ↔ P (Fin.cases y (fun _ => x)) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  let a := Classical.choice N.nonempty
  let ρ : Env N d := ⟨fun i => Sum.elim (fun _ => a) id (σ i),fun _ => a⟩
  let u : Fin d → Fin (d+2) := fun i =>
    Sum.elim (Fin.cases 0 (fun _ => 1)) (fun _ => i.succ.succ) (σ i)
  let v := fun i => Term.bound (u i)
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cp
  refine ⟨d,φ.bind v,ρ,hp.bind_l v,cv,fun x y => ?_⟩
  refine (Formula.satisfies_rename _ u φ).trans ((Formula.closed_env_l φ cp ?_).trans (read _))
  funext i
  change ((ρ.push x).push y).bound (u i) = Sum.elim _ _ (σ i)
  dsimp [ρ,u,Env.push]
  cases hs : σ i with
  | inr z =>
    change Sum.elim (fun _ => a) id (σ i) = z
    rw [hs]
    rfl
  | inl j => exact Fin.cases rfl (fun _ => rfl) j

theoremₛ all_l {U : Fin m → (Fin n → N.Domain) → Prop}
    (h : ∀ i, Dj_query_d N (U i)) : Dj_query_d N (fun x => ∀ i, U i x) := by
  induction m with
  | zero =>
    have ht : Pr_sigma1_d (.truth : Formula 1 0) := .bounded
      (by simpa only [pr_base_m,source_core_l,spred_core_l] using
        (Pr_delta_d.pure (.truth : Formula.IsDelta0 (.truth : Formula 1 0))))
    exact ⟨0,.truth,Fin.elim0,ht,trivial,fun _ => ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩⟩
  | succ m ih =>
    exact ((h 0).conj_l (ih (fun i => h i.succ))).iff_l fun _ =>
      ⟨fun ⟨t,u⟩ => Fin.cases t u,fun t => ⟨t 0,fun i => t i.succ⟩⟩

/-- 消去一份有限行表。左侧 m 个公开坐标不变，后 n 个坐标全量化。 -/
theoremₛ rows_l {P : (Fin m → N.Domain) → (Fin n → N.Domain) → Prop}
    (h : Dj_query_d N (n := m+n) (fun x =>
      P (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd m j)))) :
    Dj_query_d N (fun x => ∃ y, P x y) := by
  induction n with
  | zero =>
    refine h.iff_l fun x => ⟨fun a => ⟨_,a⟩,?_⟩
    rintro ⟨y,b⟩
    have e : y = fun j => x (Fin.natAdd m j) := funext fun j => Fin.elim0 j
    exact e ▸ b
  | succ n ih =>
    let W := fun (x : Fin m → N.Domain) (y : Fin n → N.Domain) => ∃ z,
      P x (Fin.lastCases (motive := fun _ => N.Domain) z y)
    let s : Fin (m+n+1) → Fin (m+n+1) :=
      Fin.lastCases (motive := fun _ => Fin (m+n+1)) 0 Fin.succ
    have t : Dj_query_d N (n := m+n) (fun x =>
        W (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd m j))) := by
      refine (h.rename_l s).exists_l.iff_l fun x => exists_congr fun z => ?_
      have e (i : Fin (m+n)) : Fin.cases z x (s i.castSucc) = x i := by
        simp only [s,Fin.lastCases_castSucc,Fin.cases_succ]
      have left : (fun i : Fin m => Fin.cases z x (s (Fin.castAdd (n+1) i))) =
          (fun i => x (Fin.castAdd n i)) := funext fun i => e (Fin.castAdd n i)
      have right : (fun j : Fin (n+1) => Fin.cases z x (s (Fin.natAdd m j))) =
          Fin.lastCases (motive := fun _ => N.Domain) z (fun j : Fin n => x (Fin.natAdd m j)) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · change Fin.cases (motive := fun _ => N.Domain) z x (s (Fin.last (m+n))) = _
          simp only [s,Fin.lastCases_last,Fin.cases_zero]
        · rw [Fin.lastCases_castSucc]
          exact e (Fin.natAdd m i)
      rw [left,right]
    refine (ih t).iff_l fun x => ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,?_⟩
    rintro ⟨y,r⟩
    refine ⟨fun i => y i.castSucc,y (Fin.last n),?_⟩
    have e : Fin.lastCases (motive := fun _ => N.Domain) (y (Fin.last n))
        (fun i : Fin n => y i.castSucc) = y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.lastCases_last]
      · rw [Fin.lastCases_castSucc]
    rw [e]
    exact r

end Dj_query_d
end YesMetaZFC.SetTheory.InnerModel
