import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanNarrow

/-! # 同高层上的内部二元程序及其在继续归约时的保持 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}

variable (k : M.Models KP)

set_predicate Dj_coal_d / dj_coal_m (ω H c R) in M using k, (kp_pair_l k), k.1 :=
  ⟪∃ a i s, Dj_binary_d(ω,H,a,i,s) ∧ ∀ x ∈ H, ∀ y ∈ H,
    rd_entry0_sat_l(x,y,R) ↔ Ssk_wit_d(ω,c,H,y,a,i,s,x)⟫

set_predicate Dj_pair_preserve_d / dj_pair_preserve_m (ω H c d) in M
    using k, (kp_pair_l k), k.1 :=
  ⟪∀ T, Dj_coal_d(ω,H,c,T) → Dj_coal_d(ω,H,d,T)⟫

/-- 从固定根解释 c 出发，每次保持均可进一步读出 R。无需诸解释全序。 -/
set_predicate Dj_flame_d / dj_flame_m (ω H Γ c R) in M using k, (kp_pair_l k), k.1 :=
  ⟪∀ d ∈ Γ, Dj_pair_preserve_d(ω,H,c,d) → ∃ e ∈ Γ,
    Dj_pair_preserve_d(ω,H,d,e) ∧ Dj_coal_d(ω,H,e,R)⟫

/-- 每个实际可达的解释，都在相同载体上有一次正负读取。
    这是向归约证明索取的语义条件，不是微步归纳所用的对象谓词。 -/
def Dj_flame_system_d (ω H η Γ : M.Domain) : Prop :=
  ∀ c, M.mem c Γ → ∃ P V, ∃ src : Spred_d (kp_pair_l k) c H P V,
    Ra_closed_d P H ∧ (∃ θ, Ra_pr1_d k ω c H θ ∧ M.MemberSubset η θ) ∧
    ∃ d, M.mem d Γ ∧ ∃ Q W D g, ∃ low : Spred_d (kp_pair_l k) d H Q W,
      Dj_names_d k ω low src D g ∧
        Dj_query_d (smdl_structure_l (kp_pair_l k) (R := W) low.1.2.1) (n := 2)
          (fun x => Rd_entry_d (x 0).val (x 1).val g)

end YesMetaZFC.SetTheory.InnerModel
