import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbeTransfer
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIndexLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower

/-! # 长超幂与逐段迭代上的低子集收集判据

只要求在源层、目标层各有一个内元素收齐本层的指定子集，不把所有
外部子集都放入内层。正向用目标每个元素各自的像窗口；逆向用
源内传递包反射，不将共尾性误作满射。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t Z₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
set_predicate Dj_bucket_d / dj_bucket_m (X κ D) in M using e :=
  ⟪∀ x ∈ X, x ⊆ κ → x ∈ D⟫

variable (e : Extensional M) in
set_predicate Dj_collected_d / dj_collected_m (X κ) in M using e :=
  ⟪∃ D ∈ X, Dj_bucket_d(X,κ,D)⟫

theoremₛ Spred_s0map_d.collected_l {src : Spred_d I c X U R} {dst : Spred_d I d Y V S}
    (h : Spred_s0map_d I c R d S j src.1 dst.1)
    (lx : Ra_level_d U X) (ty : M.TransitiveSet Y)
    (co : Ra_cofinal_d Y j) (move : Rd_entry_d κ δ j) :
    Dj_collected_d X κ ↔ Dj_collected_d Y δ := by
  obtain_dep ⟨_,_,lev⟩ := lx
  have tx := ja_value_trans_l K lev
  constructor
  · rintro ⟨A,ax,all⟩
    obtain_dep ⟨B,by',ab⟩ := h.inject.1.2.2 A ax
    refine ⟨B,by',?_⟩
    intro y yy sub
    obtain_dep ⟨a,b,leg,hit⟩ := co y yy
    let φ := dj_bucket_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    let ρ (x u w : M.Domain) : Env M 3 := ⟨fun i => [x,u,w].get i,fun _ => x⟩
    have sat x u w : Formula.satisfies (ρ x u w) φ ↔ Dj_bucket_d x u w :=
      dj_bucket_sat_l ..
    have same := h.base_l I k src dst tx ty (p := φ) (.forallMem _ (.imp (.atom ..) (.mem ..)))
      (dj_bucket_m_freeClosed _ _ _ rfl rfl rfl) (ρ a κ A) (ρ b δ B)
      (Fin.cases leg (Fin.cases move (Fin.cases ab (fun i => i.elim0))))
    have agree : Dj_bucket_d a κ A := fun x xa => all x (tx a (h.inject.1.input_mem_of_pairMember leg) x xa)
    exact (sat b δ B).mp (same.mp ((sat a κ A).mpr agree)) y hit sub
  · rintro ⟨B,by',all⟩
    obtain_dep ⟨a,b,ab,hit⟩ := co B by'
    obtain_dep ⟨A,ax,tr,aa⟩ := ja_transitive_enclosure_l Z lev (h.inject.1.input_mem_of_pairMember ab)
    obtain_dep ⟨L,_,al⟩ := h.inject.1.2.2 A ax
    have tl := (h.transitive_l I k src dst tx ty al).mp tr
    refine ⟨A,ax,?_⟩
    intro x xx sub
    obtain_dep ⟨y,yy,xy⟩ := h.inject.1.2.2 x xx
    have yb := all y yy ((h.subset_l I k src dst tx ty xy move).mp sub)
    exact (h.mem_l k src dst xy al).mpr (tl B (tl b ((h.mem_l k src dst ab al).mp aa) B hit) y yb)

theoremₛ Dj_iterate_d.collected_l {i a} (hw : M.IsOmega ω)
    (it : Dj_iterate_d k D X U i a Y V) (ux : M.MemberSubset U X) (kd : M.mem κ D) :
    Dj_collected_d X κ ↔ Dj_collected_d Y κ := by
  obtain_dep ⟨j,leg⟩ := it.leg_l Z
  obtain ⟨s,_,_,fix⟩ := leg.base_l Z ux
  obtain_dep ⟨_,_,_,_,src,dst,g⟩ := s.graph
  exact g.collected_l (src := src) (dst := dst) Z s.level s.trans (leg.cofinal_l Z hw) (fix κ kd)


end YesMetaZFC.SetTheory.InnerModel
