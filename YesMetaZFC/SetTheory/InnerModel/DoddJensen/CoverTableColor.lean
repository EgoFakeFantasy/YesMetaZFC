import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedSlice

/-! # 长幂上附加谓词的逐代表解释

仅要求谓词逐点的值由相应正集给出，不要求谓词本身是域内元素。
这是对实际坍塌图的模型内性质。作为归纳起点，域内参数在原图下的
像总有这个性质。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {δ j G F R S : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_table_color_d / dj_table_color_m (δ j G F R S) in M using e :=
  ⟪∀ h ∈ G, ∀ ξ ∈ δ, ∀ y, Dj_realize_d(F,h,ξ,y) →
    ∃ a b, rd_entry0_sat_l(a,b,j) ∧ ξ ∈ b ∧
      ∀ i ∈ a, ∀ x, rd_entry0_sat_l(i,x,h) → (x ∈ R ↔ y ∈ S)⟫

variable {c X E d T V : M.Domain}

def Dj_colored_los_d (k : M.Models KP)
    (src : Spred_d (kp_pair_l k) c X R E) (dst : Spred_d (kp_pair_l k) d T S V)
    (δ j G F : M.Domain) {n} (φ : Formula 1 n) : Prop :=
  let N := smdl_structure_l (kp_pair_l k) (R := E) src.1.2.1
  let P := smdl_structure_l (kp_pair_l k) (R := V) dst.1.2.1
  ∀ ξ, M.mem ξ δ → ∀ (h : Fin n → M.Domain), (∀ r, M.mem (h r) G) →
    ∀ η : Env P n, (∀ r, Dj_realize_d F (h r) ξ (η.bound r).val) →
    Dj_at_seed_d j ξ fun i => ∀ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

def Dj_table_trace_d (k : M.Models KP) (src : Spred_d (kp_pair_l k) c X R E)
    (κ L G : M.Domain) : Prop :=
  let N := smdl_structure_l (kp_pair_l k) (R := E) src.1.2.1
  ∀ {n} (h : Fin n → M.Domain), (∀ r, M.mem (h r) G) →
    ∀ {φ : Formula 1 n}, Pr_sigma1_d φ → φ.FreeClosed →
    ∃ J, M.mem J L ∧ M.MemberSubset J κ ∧ ∀ i, M.mem i κ → ∀ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) →
      (M.mem i J ↔ Formula.satisfies ρ φ)

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)

include real

theoremₛ Dj_real_d.color_l (main : Dj_principal_d κ δ X G T F m) (sv : Rd_entry_d R S m) :
    Dj_table_color_d δ j G F R S := by
  intro h hg ξ xd y hy
  obtain_dep ⟨g,gg,con,_⟩ := ((main.2 _ _).mp sv).2
  let r : Env M 2 := ⟨Fin.cases y (fun _ => S),fun _ => S⟩
  have yes := real.mem_l Z (.bound (0 : Fin 2)) (.bound 1) rfl rfl ξ xd
    (Fin.cases h (fun _ => g)) (Fin.cases hg (fun _ => gg)) r
    (Fin.cases hy (fun _ => real.const_at_l Z main xd gg con sv))
  exact (real.inter_l Z (real.principal_l Z xd) yes).mono_l
    (Q := fun i => ∀ x, Rd_entry_d i x h → (M.mem x R ↔ M.mem y S))
    fun i ok x ix => ok.2 (Fin.cases (motive := fun _ : Fin 2 => M.Domain) x (fun _ => R)) (Fin.cases ix (fun _ => con i ok.1))

theoremₛ Dj_real_d.colored_pure_l (choice : Dj_choice_d κ L G) (tx : M.TransitiveSet X)
    {n} {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed) :
    Dj_colored_los_d k src dst δ j G F (pr_base_m φ) := by
  intro ξ xd h hg η rep
  have yes := real.los_l Z choice hp cp ξ xd h hg (pr_env_l I (hs := dst) η) rep
  refine yes.mono_l fun i hi ρ e => ?_
  rw [pr_base_sat_l I k src tx ρ _ hp,pr_base_sat_l I k dst (real.trans_l Z) η _ hp]
  exact (Formula.closed_env_l _ cp (ρ := pr_env_l I (hs := src) ρ) (η := ⟨(pr_env_l I (hs := src) ρ).bound,fun _ => i⟩)
    rfl).trans (hi _ e)

theoremₛ Dj_real_d.colored_mem_l {n} (s t : Term n)
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    Dj_colored_los_d k src dst δ j G F (pr_mem_m s t) := by
  intro ξ xd h hg η rep
  have yes := real.mem_l Z s t hs ht ξ xd h hg (pr_env_l I (hs := dst) η) rep
  refine yes.mono_l fun i hi ρ e => ?_
  cases s with
  | free => cases hs
  | bound a =>
    cases t with
    | free => cases ht
    | bound b =>
      exact (pr_mem_sat_l I k src ρ (.bound a) (.bound b)).trans
        ((hi (pr_env_l I (hs := src) ρ).bound e).trans
          (pr_mem_sat_l I k dst η (.bound a) (.bound b)).symm)

theoremₛ Dj_real_d.colored_bool_l {n} {φ ψ χ : Formula 1 n} (op : Prop → Prop → Prop)
    (f : Dj_colored_los_d k src dst δ j G F φ)
    (g : Dj_colored_los_d k src dst δ j G F ψ)
    (test : ∀ {B : Structure.{u}} (ρ : Env B n), Formula.satisfies ρ χ ↔
      op (Formula.satisfies ρ φ) (Formula.satisfies ρ ψ)) :
    Dj_colored_los_d k src dst δ j G F χ := by
  intro ξ xd h hg η rep
  refine (real.inter_l Z (f ξ xd h hg η rep) (g ξ xd h hg η rep)).mono_l fun i st ρ e => ?_
  rw [test ρ,test η,st.1 ρ e,st.2 ρ e]

end YesMetaZFC.SetTheory.InnerModel
