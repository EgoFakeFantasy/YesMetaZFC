import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSmall
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverReduction

/-! # 在选壳之后才确定的小基关系

已有壳及其整个 E 上的长良基性时，任取一张 E 中 z² 上的关系。
目标关系由壳图直接给出，无须预留。基数条件仍只在 K 内使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g r D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw

theoremₛ Lr_map_d.window_square_l {z z'}
    (h : Lr_map_d k ω B j Φ) (mv : Rd_entry_d z z' j)
    (rs : Rd_entry_d R S j) (rel : M.IsSetRelationOn I R z) : M.IsSetRelationOn I S z' := by
  let φ : Formula 1 2 := Formula.forallMem (.bound 1) (Formula.existsMem (.bound 1)
    (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let ρ (b x : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => x),fun _ => b⟩
  have sat b x : Formula.satisfies (ρ b x) φ ↔
      ∀ p, M.mem p x → ∃ u, M.mem u b ∧ ∃ v, M.mem v b ∧ KPair_d M p u v := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  have eq := h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (ρ z R) (ρ z' S) (Fin.cases mv (fun _ => rs))
  have src : ∀ p, M.mem p R → ∃ u, M.mem u z ∧ ∃ v, M.mem v z ∧ KPair_d M p u v := by
    intro p pr
    obtain_dep ⟨u,v,pair⟩ := rel.1 p pr
    obtain ⟨uz,vz⟩ := rel.2 u v ⟨p,pair,pr⟩
    exact ⟨u,uz,v,vz,pair⟩
  have tgt := (sat z' S).mp (eq.mp ((sat z R).mpr src))
  constructor
  · intro p ps
    obtain_dep ⟨u,_,v,_,pair⟩ := tgt p ps
    exact ⟨u,v,pair⟩
  · rintro u v ⟨p,pair,ps⟩
    obtain_dep ⟨_,uz,_,vz,tag⟩ := tgt p ps
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
    exact ⟨uz,vz⟩

theoremₛ Dj_reduction_d.window_restrict_l {z z' Q U₀ S₀ P} {t : Core.Domain}
    (od : M.IsOrdinal δ) (inf : M.IsInfiniteCardinal I ω μ)
    (bad : Dj_failure_d k ω μ t.val U)
    (g : Dj_reduction_d Z hw od bad.ordinal μ κ η B j A Q U₀ S₀ P E F Φ)
    (cover : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (res : M.IsRestrictionOf I r j E) (ze : M.mem z η)
    (mv : Rd_entry_d z z' j) (wf : Dj_long_wf_d k ω z r z')
    (re : M.mem R E) (rel : M.IsSetRelationOn I R z) :
    ∃ S X Y q, Rd_entry_d R S q ∧ M.IsSetRelationOn I S z' ∧ Dj_core_d k ω S ∧
      Ja_value_d R η X ∧ Ja_value_d S t.val Y ∧ M.MemberSubset X E ∧ M.MemberSubset Y F ∧
      Rd_entry_d X Y j ∧ M.IsRestrictionOf I q j X ∧ Dj_frame_d k z X z' Y q ∧
      (∀ x y, Rd_entry_d x y q → Rd_entry_d x y r) ∧
      Ra_cofinal_d Y q ∧ Dj_long_wf_d k ω z q z' := by
  let h := g.toLr_map_d
  obtain_dep ⟨S,rs⟩ := h.value_l (g.subLevel R (g.subPart R re))
  have cs := g.target R S (g.subPart R re) rs
  have zt := (h.mem_l Z hw mv g.image).mp ze
  have high := Lr_map_d.window_square_l C hw h mv rs rel
  obtain_dep ⟨X,lx⟩ := ja_value_exists_l K R η
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K S t.val
  have part := cs.predicate_part_l C hw wt ct zt ly high
  have yf : M.MemberSubset Y F :=
    fun y yy => (g.targetPart y).mpr ((part y).mp yy).1
  obtain_dep ⟨xy,xe,q,cut,fr,sub,co,pass⟩ :=
    g.toDj_lift_d.window_small_l C hw inf bad cover read rs lx ly g.part yf res ze mv wf
  have sf := (h.mem_l Z hw rs g.part).mp re
  have sy := (part S).mpr ⟨(g.targetPart S).mp sf,ja_relation_self_l Z (bad.ordinal.mem zt) high⟩
  have rx := (h.mem_l Z hw rs xy).mpr sy
  exact ⟨S,X,Y,q,(cut.2 R S).mpr ⟨rx,rs⟩,high,cs,lx,ly,xe,yf,xy,cut,fr,sub,co,pass⟩

end YesMetaZFC.SetTheory.InnerModel
