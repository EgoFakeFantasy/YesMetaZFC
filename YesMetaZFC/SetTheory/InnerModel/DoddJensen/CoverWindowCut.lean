import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowDomain

/-! # 反射上层逐段号表，固定下层整段序数

不要求下壳已含上层的号表，逐个用 Σ₁ 反射取内部单射即可。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include h tx ty

theoremₛ Spred_s1map_d.window_number_l
    (ee : Rd_entry_d γ η j) (zz : Rd_entry_d ζ ζ j)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ) :
    ∀ ξ, M.mem ξ γ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ ζ := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .neg (co_inj0_m (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .neg (co_inj0_delta_l ..) }
  let ρ (b : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => ζ),fun _ => b⟩
  have read b f : φ.denote (ρ b) f ↔ ¬ M.IsSetInjectionFromTo I f b ζ := by
    simp only [φ,schema_read,Formula.satisfies_neg_iff,co_inj0_sat_l Z.1,co_inj0_iff_l k]
    rfl
  intro ξ xg
  obtain_dep ⟨a,_,xa⟩ := h.inject.1.2.2 ξ (tx γ (h.inject.1.input_mem_of_pairMember ee) ξ xg)
  obtain_dep ⟨F,fy,inj⟩ := num a (((h.s0_l I).mem_l k sx sy xa ee).mp xg)
  apply Classical.byContradiction
  intro none
  have all := (h.forall_l k sx sy tx ty φ (ρ ξ) (ρ a) (Fin.cases xa (fun _ => zz))).mp
    (fun f fx => (read ξ f).mpr (fun good => none ⟨f,fx,good⟩))
  exact (read a F).mp (all F fy) inj

theoremₛ Spred_s1map_d.window_fixed_l (cl : Rd_closed_d X)
    (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j) (zz : Rd_entry_d ζ ζ j)
    (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ) :
    (γ = η ∨ M.mem γ η) ∧ ∀ ξ, M.mem ξ γ → Rd_entry_d ξ ξ j := by
  have og := ((h.s0_l I).ordinal_l k sx sy tx ty ee).mpr oe
  refine ⟨(h.s0_l I).ordinal_progress_l Z sx sy tx ty og ee,?_⟩
  intro ξ xg
  obtain_dep ⟨f,fx,inj⟩ := h.window_number_l Z sx sy tx ty ee zz num ξ xg
  exact (h.s0_l I).probe_fixed_l Z sx sy tx ty cl zz fix (og.mem xg)
    (tx γ (h.inject.1.input_mem_of_pairMember ee) ξ xg) fx inj

end YesMetaZFC.SetTheory.InnerModel

/-! # 下降壳的基谓词只可能为原谓词或它的严格方块截面

若沿下降壳的图把各个小序数固定，反射实际关系约束就排除了额外
有序对。真正缩短时，整个原像因此已经属于原来的低层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Spred_s1map_d.window_cut_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j) (zz : Rd_entry_d ζ ζ j)
    (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (num : ∀ ξ, M.mem ξ η → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ)
    (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η) (ba : Rd_entry_d B A j) :
    (γ = η ∧ B = A) ∨ (M.mem γ η ∧ M.mem B E ∧
      ∃ Q, M.IsCartesianProduct I Q γ γ ∧ Ra_cut_d A Q B) := by
  obtain ⟨lg,pts⟩ := h.window_fixed_l Z sx sy tx ty cl oe ee zz fix num
  have g := h.s0_l I
  rcases lg with eq | ge
  · subst γ
    obtainₛ D,sq := ⟪η ×ₖ η⟫
    refine .inl ⟨rfl,g.low_relation_l Z sx sy tx ty pts cl sq ba ?_⟩
    intro z za
    obtain_dep ⟨a,b,ab⟩ := rel.1 z za
    obtain ⟨ae,be⟩ := rel.2 a b ⟨z,ab,za⟩
    exact (sq z).mpr ⟨a,ae,b,be,ab⟩
  let φ : Formula 1 2 := Formula.forallMem (.bound 1) (Formula.existsMem (.bound 1)
    (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let ρ (i r : M.Domain) : Env M 2 := ⟨Fin.cases i (fun _ => r),fun _ => i⟩
  have sat i r : Formula.satisfies (ρ i r) φ ↔
      ∀ z, M.mem z r → ∃ a, M.mem a i ∧ ∃ b, M.mem b i ∧ KPair_d M z a b := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  have delta : φ.IsDelta0 := .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
  have mv := g.base_l I k sx sy tx ty (p := φ) delta (by simp -implicitDefEqProofs [φ])
    (ρ γ B) (ρ η A) (Fin.cases ee (fun _ => ba))
  have small := (sat γ B).mp (mv.mpr ((sat η A).mpr (by
    intro z za
    obtain_dep ⟨a,b,ab⟩ := rel.1 z za
    obtain ⟨ae,be⟩ := rel.2 a b ⟨z,ab,za⟩
    exact ⟨a,ae,b,be,ab⟩)))
  have ecl := le.closed
  have eg := le.low γ ge
  obtain_dep ⟨Q,qe,sq⟩ := ja_prod_l k ecl.1 eg eg
  have check z (zq : M.mem z Q) : M.mem z B ↔ M.mem z A := by
    obtain_dep ⟨a,ag,b,bg,ab⟩ := (sq z).mp zq
    exact g.mem_l k sx sy (g.low_pair_l Z sx sy tx ty pts cl ag bg ab) ba
  have cut : Ra_cut_d A Q B := by
    constructor
    · intro z zb
      have zq := (sq z).mpr (small z zb)
      exact ⟨zq,(check z zq).mp zb⟩
    · exact fun z zq => (check z zq).mpr
  exact .inr ⟨ge,ecl.2 Q qe B cut,Q,sq,cut⟩

end YesMetaZFC.SetTheory.InnerModel
