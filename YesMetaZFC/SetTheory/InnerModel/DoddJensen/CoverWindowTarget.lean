import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCharts
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRestriction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowProjection

/-! # 未知长幂良基性之前的窗口初等图

把相对层及其全部内部公式真值限制到同一张原壳图。目标层只是 F
的子集，不把它当成 F 的元素。后取请求若落在此子域内，使用
本次限制而不是另取一个同构像。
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

theoremₛ Dj_reduction_d.window_target_l {z z' Q U₀ S₀ P} {t : Core.Domain}
    (od : M.IsOrdinal δ) (inf : M.IsInfiniteCardinal I ω μ)
    (bad : Dj_failure_d k ω μ t.val U)
    (g : Dj_reduction_d Z hw od bad.ordinal μ κ η B j A Q U₀ S₀ P E F Φ)
    (cover : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (read : dj_row_formula_l ∈ Φ)
    (wt : M.mem ω t.val) (ct : Core.IsCardinal J t)
    (res : M.IsRestrictionOf I r j E) (ze : M.mem z η)
    (mv : Rd_entry_d z z' j)
    (books : ∀ X Y, Rd_entry_d X Y j → M.MemberSubset Y F → (∃ x, M.mem x X) →
      Dj_elementary_d k ω X Y j)
    (re : M.mem R E) (rel : M.IsSetRelationOn I R z) :
    ∃ S X Y q, Rd_entry_d R S q ∧ M.IsSetRelationOn I S z' ∧ Dj_core_d k ω S ∧
      Ja_value_d R η X ∧ Ja_value_d S t.val Y ∧ M.MemberSubset X E ∧ M.MemberSubset Y F ∧
      Rd_entry_d X Y j ∧ M.IsRestrictionOf I q j X ∧ Dj_frame_d k z X z' Y q ∧
      (∀ x y, Rd_entry_d x y q → Rd_entry_d x y r) ∧
      Ra_cofinal_d Y q ∧ Dj_elementary_d k ω X Y j ∧ Dj_embedding_d k ω X Y q ∧
      (∀ y, M.mem y Y → (∃ x, Rd_entry_d x y j) → ∃ x, Rd_entry_d x y q) := by
  let h := g.toLr_map_d
  obtain_dep ⟨S,rs⟩ := h.value_l (g.subLevel R (g.subPart R re))
  have cs := g.target R S (g.subPart R re) rs
  have zt := (h.mem_l Z hw mv g.image).mp ze
  have high := Lr_map_d.window_square_l C hw h mv rs rel
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K S t.val
  have part := cs.predicate_part_l C hw wt ct zt ly high
  have yf : M.MemberSubset Y F :=
    fun y yy => (g.targetPart y).mpr ((part y).mp yy).1
  have lt := bad.limit_l Z hw inf
  have dt := (g.toLr_map_d.mem_l Z hw g.move g.image).mp g.above
  have dy := ja_value_ordinals_l K lt.1 ly δ dt
  obtain_dep ⟨X,q,oe,lx,xy,cut,fr,_⟩ :=
    g.toDj_lift_d.row_frame_l C hw read rs g.image lt.1 ly dy g.move dy
  have m := g.toLr_map_d
  have xe : M.MemberSubset X E := by
    intro x xx
    obtain_dep ⟨y,yy,e⟩ := fr.inject.1.2.2 x xx
    exact (m.mem_l Z hw ((cut.2 x y).mp e).2 g.part).mpr (yf y yy)
  have sub x y (e : Rd_entry_d x y q) : Rd_entry_d x y r := by
    obtain ⟨xx,xj⟩ := (cut.2 x y).mp e
    exact (res.2 x y).mpr ⟨xe x xx,xj⟩
  have zx := ja_value_ordinals_l K oe lx z ze
  have f' : Dj_frame_d k z X z' Y q :=
    ⟨(cut.2 z z').mpr ⟨zx,mv⟩,fr.inject,fr.closed,fr.delta,fr.sep,
      fun φ ρ => ja_uniform_l Z oe lx zx zx φ ρ⟩
  have sf := (h.mem_l Z hw rs g.part).mp re
  have sy := (part S).mpr ⟨(g.targetPart S).mp sf,ja_relation_self_l Z (bad.ordinal.mem zt) high⟩
  have rx := (h.mem_l Z hw rs xy).mpr sy
  have el := books X Y xy yf ⟨z,zx⟩
  obtain_dep ⟨c,L,d,N,q₀,src,dst,restr,map⟩ := el
  have same : q₀ = q := restr.1.eq_of_pairMember_iff Z.1 cut.1
    (fun x y => (restr.2 x y).trans (cut.2 x y).symm)
  subst q₀
  have emb : Dj_embedding_d k ω X Y q := ⟨ja_value_trans_l K lx,ja_value_trans_l K ly,
    c,L,d,N,src,dst,map⟩
  refine ⟨S,X,Y,q,(cut.2 R S).mpr ⟨rx,rs⟩,high,cs,lx,ly,xe,yf,xy,cut,f',sub,?_,
    ⟨c,L,d,N,q,src,dst,restr,map⟩,emb,?_⟩
  · intro y yy
    obtain_dep ⟨b,bt,V,lv,yv⟩ := (ja_limit_l K lt ly y).mp yy
    obtain_dep ⟨d,du,bd⟩ := ((bad.cofinal_l Z hw inf).2.2 b).mp bt
    obtain_dep ⟨c,cd⟩ := cover d du
    have ce := (m.mem_l Z hw cd g.image).mpr (bad.sub d du)
    obtain_dep ⟨T,tc⟩ := ja_value_exists_l K R c
    obtain_dep ⟨W,tw,lw⟩ := lr_moving_map_l Z hw read rs m cd tc
    exact ⟨T,W,(cut.2 T W).mpr ⟨ja_value_mem_l K ce tc lx,tw⟩,
      ja_value_mono_l K ((lt.1.mem (bad.sub d du)).transitive b bd) lv lw y yv⟩
  · intro y yy seen
    obtain_dep ⟨x,e⟩ := seen
    exact ⟨x,(cut.2 _ _).mpr ⟨(m.mem_l Z hw e xy).mpr yy,e⟩⟩

end YesMetaZFC.SetTheory.InnerModel
