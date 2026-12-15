import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanGates

/-! # 由内部图逐行组成一张贯穿两层的满射 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


omit Z in
theoremₛ dj_span_single_l {x u v}
    (one : Dj_span_name_d H D x) (uh : M.mem u H) (vh : M.mem v H)
    (xu : Rd_entry_d x u D) (xv : Rd_entry_d x v D) : u = v := by
  obtain ⟨w,_,_,test⟩ := one
  exact (test u uh xu).trans (test v vh xv).symm

theoremₛ dj_span_lanes_l {G : M.Domain → Prop} (z : M.Domain → M.Domain)
    (run : Rj_expr_d X G z)
    (fwd : ∀ x, M.mem x X → Dj_span_name_d H D (z x))
    (reach : ∀ x, M.mem x X → ∃ u, M.mem u A ∧ Rd_entry_d (z x) u D)
    (full : ∀ u, M.mem u A → ∃ x, M.mem x X ∧ Rd_entry_d (z x) u D)
    (ah : M.MemberSubset A H) (fn : Fn0_d A L F)
    (onto : ∀ y, M.mem y L → ∃ u, M.mem u A ∧ Rd_entry_d u y F) :
    ∃ f, Fn0_d X L f ∧ ∃ π : M.Domain → M.Domain,
      (∀ x, M.mem x X → Rd_entry_d x (π x) f) ∧
      (∀ y, M.mem y L → ∃ x, M.mem x X ∧ π x = y) ∧
      ∀ x, M.mem x X → ∃ u, M.mem u A ∧ Rd_entry_d (z x) u D ∧ Rd_entry_d u (π x) F := by
  obtain_dep ⟨B,_,graph⟩ := run.graph
  obtainₛ f,ff,read := ⟪x ∈ X ↦ y ∈ L | ∃ t ∈ X, ∃ u ∈ A,
    rd_entry0_sat_l(x,t,B) ∧ rd_entry0_sat_l(t,u,D) ∧ rd_entry0_sat_l(u,y,F)⟫ using I
  case bound =>
    rintro x _ y ⟨_,_,_,_,_,_,uy⟩
    exact (fn.bound_l uy).2
  case total =>
    intro x xx
    obtain_dep ⟨u,ua,tu⟩ := reach x xx
    obtain_dep ⟨y,_,uy⟩ := fn.2.1 u ua
    exact ⟨y,z x,run.into _ xx,u,ua,(graph x xx _ (run.into _ xx)).mpr rfl,tu,uy⟩
  case unique =>
    rintro x xx y w ⟨t,tx,u,ua,xt,tu,uy⟩ ⟨s,sx,v,va,xs,sv,vw⟩
    obtain rfl := (graph x xx t tx).mp xt
    obtain rfl := (graph x xx s sx).mp xs
    obtain rfl := dj_span_single_l (fwd x xx) (ah _ ua) (ah _ va) tu sv
    exact (fn0_function_l k fn).1.2 u y w uy vw
  have real := fn0_of_function_l k ff
  obtain_dep ⟨π,val⟩ := rj_eval_l real
  refine ⟨f,real,π,val,?_,?_⟩
  · intro y yl
    obtain_dep ⟨u,ua,uy⟩ := onto y yl
    obtain_dep ⟨x,xx,xu⟩ := full u ua
    exact ⟨x,xx,ff.1.2 x _ y (val x xx)
      ((read x y).mpr ⟨xx,z x,run.into _ xx,u,ua,
        (graph x xx _ (run.into _ xx)).mpr rfl,xu,uy⟩)⟩
  · intro x xx
    obtain_dep ⟨_,t,tx,u,ua,xt,tu,uy⟩ := (read x _).mp (val x xx)
    exact ⟨u,ua,(graph x xx t tx).mp xt ▸ tu,uy⟩

end YesMetaZFC.SetTheory.InnerModel
