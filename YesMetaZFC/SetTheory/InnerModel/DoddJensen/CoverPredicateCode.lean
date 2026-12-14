import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateImage

/-! # 两张图在 κ 上的有界关系同像决定全部 κ 编号对象

把传递集的逆枚举本身保留在首漏前驱，域和成员矩阵落回旧层。
旧层的目标属于 K，故壳上的坍塌给出同一次逆枚举在壳中的证书。
不要求整个前驱进入壳，也不需要壳和长超幂在大于 κ 的关系上相容。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η R L N B j A a X Y T m U f : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {t : D.Domain} (ct : D.IsCardinal J t)
  (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (gap : Ra_first_gap_d R η L a X Y) (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N)
  (s : Dj_bounded_map_d X T m)
  (agree : ∀ x y, M.mem x X → Ra_bounded_d κ x → Rd_entry_d x y j → Rd_entry_d x y m)
include gap

/-- 保留给第二张图的逆枚举、两份编码的真实上界与隶属关系。 -/
private theoremₛ dj_number_code_l (tu : M.TransitiveSet U) (ux : M.mem U X)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f U κ) :
    ∃ C P h, M.MemberSubset C κ ∧ M.mem C X ∧ M.mem P X ∧ M.mem h X ∧
      Ra_bounded_d κ P ∧ Wc_iso_d C P U h := by
  have cl := (ja_value_closed_l K gap.ordinal gap.level).1
  obtain_dep ⟨C,cx,ran⟩ := cl.exists_l k .range fx fx fx
  have fn := fn0_of_function_l k inj.1
  have fd := fn.retarget_l (C := C) (fun x y xy => (ran y).mpr ⟨x,xy⟩)
  have bij : M.IsSetBijectionFromTo I f U C :=
    ⟨⟨fn0_function_l k fd,inj.2⟩,fun y yd => ((ran y).mp yd).imp fun _ h => ⟨(fn.bound_l h).1,h⟩⟩
  have ck : M.MemberSubset C κ := fun y yd => ((ran y).mp yd).elim fun _ xy => (fn.bound_l xy).2
  obtain_dep ⟨h,hx,b,_⟩ := ja_inverse_bij_l Z gap.ordinal gap.level ux cx fx bij
  have fh := fn0_of_function_l k b.1.1
  have ran' : Rd_fun_d .range h h h U := fun x =>
    ⟨fun xu => (b.2 x xu).imp fun _ z => z.2,fun ⟨_,ix⟩ => (fh.bound_l ix).2⟩
  obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l k cl cx cx
  obtain_dep ⟨P,px,pq,edge⟩ := ja_image_edge_l Z gap.ordinal gap.level cx hx fh ran' qx sq
  exact ⟨C,P,h,ck,cx,px,hx,((ra_bounded_iff_l sq).mpr (.inr pq)).mono_l ck,
    tu,fh,b.2,fun i _ n _ x _ => b.1.2 i n x,fun _ _ _ _ _ _ _ _ => edge⟩

include hw ct g ln cn s agree

theoremₛ Dj_lift_d.numbered_image_l (tu : M.TransitiveSet U) (ux : M.mem U X)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f U κ) :
    ∃ V, Rd_entry_d U V j ∧ Rd_entry_d U V m ∧ Dj_small_d k ω δ V ∧
      ∀ x y, M.mem x U → Rd_entry_d x y j → Rd_entry_d x y m := by
  obtain_dep ⟨C,P,h,ck,cx,px,hx,pk,iso⟩ := dj_number_code_l Z gap tu ux fx inj
  let l := g.toLr_map_d
  obtainₛ Q,sq := ⟪κ ×ₖ κ⟫
  have pull {x} (xx : M.mem x X) (low : Ra_bounded_d κ x) :
      ∃ y, M.mem x A ∧ Rd_entry_d x y j ∧ Rd_entry_d x y m := by
    have xl := gap.old g.above xx low
    obtain_dep ⟨y,xy⟩ := l.value_l (l.trans L (l.src_l ln) x xl)
    have cy := cn.transitive_l Z ((l.mem_l Z hw xy ln).mp xl)
    exact ⟨y,g.low_code_l Z hw g.above sq ((ra_bounded_iff_l sq).mp low) xy cy,
      xy,agree x y xx low xy⟩
  obtain_dep ⟨D',ca,cd,cd'⟩ := pull cx (.inl ck)
  obtain_dep ⟨P',pa,pp,pp'⟩ := pull px pk
  obtain_dep ⟨_,ha,β,V,kb,uv,_,small⟩ := g.collapse_l Z hw rfl ct g.above ck ca pa iso
  obtain_dep ⟨h',hh⟩ := l.value_l (g.subLevel _ ha)
  have left := g.iso_image_l Z hw cd pp uv hh iso
  obtain_dep ⟨V',_,uv'⟩ := s.graph.2.1 U ux
  obtain_dep ⟨h'',_,hh'⟩ := s.graph.2.1 h hx
  let ψ := wc_iso_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ (p q u v : M.Domain) : Env M 4 := ⟨fun i => [p,q,u,v].get i,fun _ => p⟩
  have read p q u v : Formula.satisfies (ρ p q u v) ψ ↔ Wc_iso_d p q u v := wc_iso_sat_l Z.1 ..
  have eq := s.delta (φ := ψ) (wc_iso_delta_l ..) (by simp -implicitDefEqProofs [ψ])
    (ρ C P U h) (ρ D' P' V' h'') (Fin.cases cd' (Fin.cases pp' (Fin.cases uv'
      (Fin.cases hh' (fun i => i.elim0)))))
  have right := (read D' P' V' h'').mp (eq.mp ((read C P U h).mpr iso))
  have same := right.graph_unique_l Z left
  refine ⟨V,uv,right.unique_l Z left ▸ uv',l.unique_l kb g.move ▸ small,?_⟩
  intro x y xu xy
  obtain_dep ⟨i,ic,ix⟩ := iso.onto x xu
  have fi := g.fixed i (ck i ic)
  have mi := agree i i (s.source C cx i ic) (.inl (g.limit.1.transitive i (ck i ic))) fi
  obtain_dep ⟨z,_,xz⟩ := s.graph.2.1 x (s.source U ux x xu)
  let σ (u v w : M.Domain) : Env M 3 := ⟨Fin.cases u (Fin.cases v (fun _ => w)),fun _ => u⟩
  let χ := rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have row u v w : Formula.satisfies (σ u v w) χ ↔ Rd_entry_d u v w := rd_entry0_sat_l Z.1 ..
  have mv := s.delta (φ := χ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [χ])
    (σ i x h) (σ i z h') (Fin.cases mi (Fin.cases xz (fun _ => same ▸ hh')))
  have iz := (row i z h').mp (mv.mp ((row i x h).mpr ix))
  exact (fn0_function_l k left.function).1.2 i z y iz ((l.entry_l Z hw fi xy hh).mp ix) ▸ xz

end YesMetaZFC.SetTheory.InnerModel
