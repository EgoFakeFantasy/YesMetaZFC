import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowOverlap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerOperation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowShell
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderProjection

/-! # 从相对层到完整遗传窗口的二元真值零延拓

每张局部表本身就在相应的小传递域中，故其任一真实有序对的两个
坐标也在小域中。全窗口上的虚位已经为假，无需重新对大域作分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_bounded_map_d.window_pad_l {q}
    (h : Dj_bounded_map_d E F j) (lx : Ja_value_d R η X) (ty : M.TransitiveSet Y)
    (sub : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (fn : Fn0_d X Y q) (co : Ra_cofinal_d Y q)
    (bound : ∀ u, M.mem u F → ∃ v, M.mem v Y ∧ ∀ x, M.mem x u → M.mem x Y → M.mem x v)
    {p q' : M.Domain → M.Domain → Prop}
    (raw : ∀ a b, Rd_entry_d a b q → ∃ U V, Rd_entry_d U V q ∧ Dj_on_d a U p ∧ Dj_on_d b V q') :
    ∀ u v, Rd_entry_d u v j → ∃ U V, Rd_entry_d U V j ∧
      Dj_on_d u U (fun x y => M.mem x X ∧ M.mem y X ∧ p x y) ∧
      Dj_on_d v V (fun x y => M.mem x Y ∧ M.mem y Y ∧ q' x y) := by
  intro u v uv
  obtain_dep ⟨a,b,ab,ca,cb⟩ := h.window_overlap_l Z lx sub fn co bound uv
  obtain_dep ⟨U,V,edge,s,t⟩ := raw a b ab
  have fold {L D T B : M.Domain} {r : M.Domain → M.Domain → Prop}
      (tr : M.TransitiveSet L) (tl : M.mem T L)
      (bound' : ∀ x, M.mem x D → M.mem x L → M.mem x B) (read : Dj_on_d B T r) :
      Dj_on_d D T (fun x y => M.mem x L ∧ M.mem y L ∧ r x y) := by
    intro x xd y yd
    constructor
    · intro xy
      obtain ⟨xl,yl⟩ := rd_entry_transitive_l tr tl xy
      exact ⟨xl,yl,(read x (bound' x xd xl) y (bound' y yd yl)).mp xy⟩
    · rintro ⟨xl,yl,xy⟩
      exact (read x (bound' x xd xl) y (bound' y yd yl)).mpr xy
  obtain ⟨ux,vy⟩ := fn.bound_l edge
  exact ⟨U,V,sub U V edge,fold (ja_value_trans_l K lx) ux ca s,fold ty vy cb t⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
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

theoremₛ Dj_bounded_map_d.window_sync_l {q P} {t : Core.Domain}
    (h : Dj_bounded_map_d E F j) (lx : Ja_value_d R η X)
    (reg : Core.IsRegularCardinal J t) (part : Dj_region_d k ω t.val F)
    (cs : Dj_core_d k ω S) (ly : Ja_value_d S t.val Y)
    (sub : ∀ x y, Rd_entry_d x y q → Rd_entry_d x y j)
    (fn : Fn0_d X Y q) (co : Ra_cofinal_d Y q)
    {p : M.Domain → M.Domain → Prop} (rel : M.IsSetRelationOn I P Y)
    (raw : ∀ a b, Rd_entry_d a b q → ∃ U V, Rd_entry_d U V q ∧
      Dj_on_d a U p ∧ Dj_on_d b V (fun x y => Rd_entry_d x y P)) :
    ∀ u v, Rd_entry_d u v j → ∃ U V, Rd_entry_d U V j ∧
      Dj_on_d u U (fun x y => M.mem x X ∧ M.mem y X ∧ p x y) ∧
      Dj_on_d v V (fun x y => Rd_entry_d x y P) := by
  intro u v uv
  have bound := dj_window_bound_l C hw reg part cs ly
  obtain_dep ⟨U,V,e,s,a⟩ := h.window_pad_l Z lx (ja_value_trans_l K ly) sub fn co bound raw u v uv
  exact ⟨U,V,e,s,fun x xv y yv => (a x xv y yv).trans
    ⟨fun t => t.2.2,fun t => ⟨(rel.2 x y t).1,(rel.2 x y t).2,t⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel

/-! # 由真正反射壳取得相对层上的共尾局部图

只收窄图，不收窄代表函数的临界指标。共尾性来自首反例的覆盖，
初始关系 R 允许被送到不同的 S。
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

variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_lift_d.window_small_l {z z'}
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (inf : M.IsInfiniteCardinal I ω μ) (bad : Dj_failure_d k ω μ τ U)
    (cover : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (read : dj_row_formula_l ∈ Φ) (rs : Rd_entry_d R S j)
    (lx : Ja_value_d R η X) (ly : Ja_value_d S τ Y)
    (ef : Rd_entry_d E F j) (yf : M.MemberSubset Y F)
    (res : M.IsRestrictionOf I r j E) (ze : M.mem z η)
    (mv : Rd_entry_d z z' j) (wf : Dj_long_wf_d k ω z r z') :
    Rd_entry_d X Y j ∧ M.MemberSubset X E ∧
      ∃ q, M.IsRestrictionOf I q j X ∧ Dj_frame_d k z X z' Y q ∧
        (∀ x y, Rd_entry_d x y q → Rd_entry_d x y r) ∧
        Ra_cofinal_d Y q ∧ Dj_long_wf_d k ω z q z' := by
  have lt := bad.limit_l Z hw inf
  have dt := (g.toLr_map_d.mem_l Z hw g.move g.image).mp g.above
  have dy := ja_value_ordinals_l K lt.1 ly δ dt
  obtain_dep ⟨X',q,oe,lx',xy,cut,fr,_⟩ :=
    g.row_frame_l C hw read rs g.image lt.1 ly dy g.move dy
  obtain rfl := ja_value_unique_l K lx lx'
  have m := g.toLr_map_d
  have xe : M.MemberSubset X E := by
    intro x xx
    obtain_dep ⟨y,yy,e⟩ := fr.inject.1.2.2 x xx
    exact (m.mem_l Z hw ((cut.2 x y).mp e).2 ef).mpr (yf y yy)
  have sub x y (e : Rd_entry_d x y q) : Rd_entry_d x y r := by
    obtain ⟨xx,xj⟩ := (cut.2 x y).mp e
    exact (res.2 x y).mpr ⟨xe x xx,xj⟩
  have zx := ja_value_ordinals_l K oe lx z ze
  have f' : Dj_frame_d k z X z' Y q :=
    ⟨(cut.2 z z').mpr ⟨zx,mv⟩,fr.inject,fr.closed,fr.delta,fr.sep,
      fun φ ρ => ja_uniform_l Z oe lx zx zx φ ρ⟩
  refine ⟨xy,xe,q,cut,f',sub,?_,wf.subgraph_l C
    (dj_core_ordinal_l Z z (oe.mem ze)) hw (fun {_ _} e => sub _ _ e)⟩
  intro y yy
  obtain_dep ⟨b,bt,V,lv,yv⟩ := (ja_limit_l K lt ly y).mp yy
  obtain_dep ⟨d,du,bd⟩ := ((bad.cofinal_l Z hw inf).2.2 b).mp bt
  obtain_dep ⟨c,cd⟩ := cover d du
  have ce := (m.mem_l Z hw cd g.image).mpr (bad.sub d du)
  obtain_dep ⟨T,tc⟩ := ja_value_exists_l K R c
  obtain_dep ⟨W,tw,lw⟩ := lr_moving_map_l Z hw read rs m cd tc
  exact ⟨T,W,(cut.2 T W).mpr ⟨ja_value_mem_l K ce tc lx,tw⟩,
    ja_value_mono_l K ((lt.1.mem (bad.sub d du)).transitive b bd) lv lw y yv⟩

end YesMetaZFC.SetTheory.InnerModel
