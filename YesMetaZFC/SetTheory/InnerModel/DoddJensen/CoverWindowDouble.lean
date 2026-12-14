import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReserve

/-! # 两个迟选实参的统一预约

例如 x 是临界坐标的像，y 是后取的关系。两者不必单独在预算中
预先指定，也不要求 x 正好等于原来的 δ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


theoremₛ dj_window_double_l {n} (inf : M.IsInfiniteCardinal I ω μ)
    (D L F : M.Domain) (φ : BinarySchema n) (ρ : Env M n)
    (extra : M.CardinalLessOrEqual I E μ) :
    ∃ E₁, M.CardinalLessOrEqual I E₁ μ ∧ M.MemberSubset E E₁ ∧
      ∀ {δ κ B j : M.Domain} {Φ : List Lr_formula}, Dj_hull_map_d k ω μ δ κ B j Φ →
        (∀ y, M.mem y E₁ → ∃ x, Rd_entry_d x y j) →
        ∀ x y, M.mem x D → M.mem y L → (∃ a, Rd_entry_d a x j) → (∃ b, Rd_entry_d b y j) →
          ∃ p Y, KPair_d M p x y ∧ M.MemberSubset Y F ∧ M.CardinalLessOrEqual I Y μ ∧
            (∀ t, M.mem t Y → ∃ z, Rd_entry_d z t j) ∧
            (φ.denote ρ p Y → ∀ W, M.MemberSubset W F →
              M.CardinalLessOrEqual I W μ → φ.denote ρ p W) := by
  obtainₛ T,prod := ⟪D ×ₖ L⟫
  obtainₛ E₀,put := ⟪E ∪ {T}⟫
  obtain_dep ⟨E₁,small,sub,guard⟩ :=
    dj_window_reserve_l C hw inf T F φ ρ (ZF.infinite_insert_l I Z hw inf extra put)
  refine ⟨E₁,small,fun a h => sub _ ((put a).mpr (.inl h)),?_⟩
  intro δ κ B j Φ h hit x y xd yl left right
  obtain_dep ⟨U,ut⟩ := hit T (sub _ ((put T).mpr (.inr rfl)))
  obtain_dep ⟨a,ax⟩ := left
  obtain_dep ⟨b,by'⟩ := right
  obtain_dep ⟨p,tag⟩ := I.total x y
  have pt := (prod p).mpr ⟨x,xd,y,yl,tag⟩
  let ψ := Formula.existsMem (.bound 2 : Term 3) (kpair0_m .newest (.bound 1) (.bound 2))
  let ξ (u v R : M.Domain) : Env M 3 := ⟨fun i => [u,v,R].get i,fun _ => u⟩
  have read u v R : Formula.satisfies (ξ u v R) ψ ↔
      ∃ z, M.mem z R ∧ KPair_d M z u v := by
    simp only [ψ,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  let m := h.toLr_map_d
  have eq := m.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ])
    (.existsMem _ (kpair0_delta_l ..)) (ξ a b U) (ξ x y T)
    (Fin.cases ax (Fin.cases by' (Fin.cases ut (fun i => i.elim0))))
  obtain_dep ⟨q,qu,tq⟩ := (read a b U).mp (eq.mpr ((read x y T).mpr ⟨p,pt,tag⟩))
  obtain_dep ⟨w,qw⟩ := m.value_l (h.trans U (m.src_l ut) q qu)
  have pair := m.delta_l Z hw (kpair0_m (.bound 2 : Term 3) (.bound 0) (.bound 1))
    (by simp -implicitDefEqProofs) (kpair0_delta_l ..) (ξ a b q) (ξ x y w)
    (Fin.cases ax (Fin.cases by' (Fin.cases qw (fun i => i.elim0))))
  have tw : KPair_d M w x y :=
    (kpair0_sat_l Z.1 ..).mp (pair.mp ((kpair0_sat_l Z.1 ..).mpr tq))
  obtain rfl := kpair_unique_l M Z.1 tw tag
  obtain_dep ⟨Y,yf,sm,seen,rule⟩ := guard h hit _ pt ⟨q,qw⟩
  exact ⟨_,Y,tag,yf,sm,seen,rule⟩

end YesMetaZFC.SetTheory.InnerModel
