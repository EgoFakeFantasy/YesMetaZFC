import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandEither

/-! # 任意常参询问的逐行真迹与条件选择 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k



variable {P G : M.Domain}
variable (src : Spred_d I c H P R)
  (con : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

include con

theoremₛ Dj_table_trace_d.band_query_l (trc : Dj_table_trace_d k src κ E G)
    {n} (h : Fin n → M.Domain) (hg : ∀ a, M.mem (h a) G)
    {U : (Fin n → N.Domain) → Prop} (p : Dj_query_d N U) :
    ∃ J, M.mem J E ∧ M.MemberSubset J κ ∧ ∀ i, M.mem i κ → ∀ u : Fin n → N.Domain,
      (∀ a, Rd_entry_d i (u a).val (h a)) → (M.mem i J ↔ U u) := by
  obtain ⟨d,φ,σ,hp,cp,read⟩ := p
  obtain_dep ⟨q,qq⟩ := Classical.axiomOfChoice (fun a : Fin d =>
    con (Sum.elim (fun _ => Classical.choice N.nonempty) id (σ a)).val
      (Sum.elim (fun _ => Classical.choice N.nonempty) id (σ a)).property)
  let f (a : Fin d) := Sum.elim h (fun _ => q a) (σ a)
  have fg (a : Fin d) : M.mem (f a) G := by
    dsimp only [f]
    cases σ a with
    | inl x => exact hg x
    | inr _ => exact (qq a).1
  obtain_dep ⟨J,je,jk,ev⟩ := trc f fg hp cp
  refine ⟨J,je,jk,fun i ik u hit => ?_⟩
  let ξ : Env N d := ⟨fun a => Sum.elim u id (σ a),fun _ => Classical.choice N.nonempty⟩
  refine (ev i ik ξ ?_).trans (read u)
  intro a
  have v := (qq a).2 i ik
  dsimp only [f,ξ]
  cases z : σ a with
  | inl t => exact hit t
  | inr _ => rw [z] at v; exact v

theoremₛ Dj_band_select_d.band_query_l (part : Dj_band_select_d k src κ G)
    {n} (h : Fin n → M.Domain) (hg : ∀ a, M.mem (h a) G)
    {U : (Fin (n+1) → N.Domain) → Prop} (p : Dj_query_d N U) :
    ∃ f, M.mem f G ∧ ∀ i, M.mem i κ → ∀ u : Fin n → N.Domain,
      (∀ a, Rd_entry_d i (u a).val (h a)) → (∃ x, U (Fin.cases x u)) →
      ∃ x : N.Domain, Rd_entry_d i x.val f ∧ U (Fin.cases x u) := by
  obtain ⟨b,ψ,τ,dψ,cψ,read⟩ := p.band_pin_l
  obtain_dep ⟨r,rr⟩ := Classical.axiomOfChoice (fun j : Fin b => con (τ j).val (τ j).property)
  let l : Fin (n+b) → M.Domain := Fin.addCases h r
  have lg : ∀ i, M.mem (l i) G := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [l, Fin.addCases_left] using hg i
    | right i => simpa only [l, Fin.addCases_right] using (rr i).1
  obtain_dep ⟨f,fg,pick⟩ := part dψ cψ l lg
  refine ⟨f,fg,fun i ik => ?_⟩
  intro u hit act
  let v : Fin b → N.Domain := τ
  let ξ : Env N (n+b) := ⟨Fin.addCases u v,fun _ => Classical.choice N.nonempty⟩
  have val : ∀ j, Rd_entry_d i (ξ.bound j).val (l j) := by
    intro j
    cases j using Fin.addCases with
    | left j =>
      have eq : (ξ.bound (Fin.castAdd b j)).val = (u j).val := by
        change (Fin.addCases u v (Fin.castAdd b j) : N.Domain).val = (u j).val
        rw [Fin.addCases_left]
      rw [eq]
      simpa only [l, Fin.addCases_left] using hit j
    | right j =>
      have eq : (ξ.bound (Fin.natAdd n j)).val = (τ j).val := by
        change (Fin.addCases u v (Fin.natAdd n j) : N.Domain).val = (v j).val
        rw [Fin.addCases_right]
      rw [eq]
      simpa only [l, Fin.addCases_right] using (rr j).2 i ik
  obtain ⟨y,yes⟩ := act
  have ex : Formula.satisfies ξ (.existsE ψ) :=
    (Formula.satisfies_exists_iff ..).mpr ⟨y,(read u y).mpr yes⟩
  obtain ⟨x,ix,ok⟩ := pick i ik ξ val ex
  exact ⟨x,ix,(read u x).mp ok⟩

end YesMetaZFC.SetTheory.InnerModel
