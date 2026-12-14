import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 可执行低名语法

与任意外参的 Dj_query_d 有意区分：常量槽只能是给定低域的实际元素
或同一个默认参数。特别在存在量化时，弃用的常量槽也只能填默认值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {N : Structure.{u}} {B : N.Domain → Prop} {p : N.Domain}

private theoremₛ dj_window_conjoin_l {n} {φ ψ : Formula 1 n}
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) (hg : Pr_sigma1_d ψ) (cg : ψ.FreeClosed) :
    ∃ θ : Formula 1 n, Pr_sigma1_d θ ∧ θ.FreeClosed ∧
      ∀ ρ : Env N n, Formula.satisfies ρ θ ↔
        Formula.satisfies ρ φ ∧ Formula.satisfies ρ ψ := by
  induction hf with
  | bounded h =>
    obtain ⟨q,hq,cq,read⟩ := pr_s1_guard_l h cf hg cg
    exact ⟨q,hq,cq,fun ρ => read ρ⟩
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

variable {n m : Nat}

def dj_window_slot_d {α : Type u} {D : α → Prop} (a : α) : Option (Subtype D) → α
  | .none => a
  | .some x => x.val

/-- 公式的每个槽是输入坐标或固定参数；由此可以复合不同参数表的查询。 -/
def Dj_window_syntax_d (N : Structure.{u}) (B : N.Domain → Prop) (p : N.Domain) {n : Nat} (P : (Fin n → N.Domain) → Prop) : Prop :=
  ∃ (d : Nat) (φ : Formula 1 d) (σ : Fin d → Fin n ⊕ Option (Subtype B)), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ x : Fin n → N.Domain, Formula.satisfies
      (⟨fun i => Sum.elim x (dj_window_slot_d p) (σ i),fun _ => p⟩ : Env N d) φ ↔ P x

namespace Dj_window_syntax_d
variable {P Q : (Fin n → N.Domain) → Prop}

theoremₛ iff_l (h : Dj_window_syntax_d N B p P) (e : ∀ x, P x ↔ Q x) : Dj_window_syntax_d N B p Q := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  exact ⟨d,φ,σ,hp,cp,fun x => (read x).trans (e x)⟩

theoremₛ arg_l (h : Dj_window_syntax_d N B p P) (s : Fin n → Fin m ⊕ Option (Subtype B)) :
    Dj_window_syntax_d N B p (fun x => P (fun i => Sum.elim x (dj_window_slot_d p) (s i))) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := h
  refine ⟨d,φ,fun i => Sum.elim s Sum.inr (σ i),hp,cp,fun x => ?_⟩
  refine Iff.trans (Formula.closed_env_l φ cp ?_) (read _)
  funext i
  dsimp
  cases σ i <;> rfl

theoremₛ rename_l (h : Dj_window_syntax_d N B p P) (s : Fin n → Fin m) :
    Dj_window_syntax_d N B p (fun x => P (fun i => x (s i))) :=
  h.arg_l (fun i => .inl (s i))

theoremₛ conj_l (h : Dj_window_syntax_d N B p P) (g : Dj_window_syntax_d N B p Q) :
    Dj_window_syntax_d N B p (fun x => P x ∧ Q x) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  obtain ⟨b,ψ,τ,hq,cq,test⟩ := g
  let w : Fin (a+b) → Fin n ⊕ Option (Subtype B) := Fin.addCases (motive := fun _ => Fin n ⊕ Option (Subtype B)) σ τ
  let u := fun i : Fin a => Term.bound (Fin.castAdd b i)
  let v := fun i : Fin b => Term.bound (Fin.natAdd a i)
  have cu := (Definitional.Formula.freeClosed_bind_iff_of_closed u (fun _ => rfl) φ).mpr cp
  have cv := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) ψ).mpr cq
  obtain ⟨θ,d,c,run⟩ := dj_window_conjoin_l (N := N) (hp.bind_l u) cu (hq.bind_l v) cv
  refine ⟨a+b,θ,w,d,c,fun x => ?_⟩
  rw [run]
  apply and_congr
  · refine (Formula.satisfies_rename _ (Fin.castAdd b) φ).trans ((Formula.closed_env_l φ cp ?_).trans (read x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_left]
  · refine (Formula.satisfies_rename _ (Fin.natAdd a) ψ).trans ((Formula.closed_env_l ψ cq ?_).trans (test x))
    funext i
    simp only [Env.reindex,Function.comp_apply,w,Fin.addCases_right]

theoremₛ exists_l {U : (Fin (n+1) → N.Domain) → Prop} (h : Dj_window_syntax_d N B p U) :
    Dj_window_syntax_d N B p (fun x => ∃ y, U (Fin.cases y x)) := by
  obtain ⟨a,φ,σ,hp,cp,read⟩ := h
  let w : Fin a → Fin n ⊕ Option (Subtype B) := fun i =>
    Sum.elim (Fin.cases (Sum.inr none) Sum.inl) Sum.inr (σ i)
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
    change Sum.elim x (dj_window_slot_d p) (Sum.elim _ _ (σ i)) = dj_window_slot_d p z
    rw [hs]
    rfl
  | inl j =>
    revert hs
    refine Fin.cases (fun _ => rfl) (fun l h => ?_) j
    change Sum.elim x (dj_window_slot_d p) (Sum.elim _ _ (σ i)) = x l
    rw [h]
    rfl

theoremₛ plug_l {P : (Fin (n+1) → N.Domain) → Prop} (h : Dj_window_syntax_d N B p P)
    {a : N.Domain} (g : Dj_window_syntax_d N B p (n := 1) (fun x => x 0 = a)) :
    Dj_window_syntax_d N B p (n := n) (fun x => P (Fin.cases a x)) := by
  refine (h.conj_l (g.rename_l (m := n+1) fun _ => 0)).exists_l.iff_l ?_
  intro x
  change (∃ y, P (Fin.cases y x) ∧ y = a) ↔ _
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy,fun hx => ⟨a,hx,rfl⟩⟩

end Dj_window_syntax_d

end YesMetaZFC.SetTheory.InnerModel
