import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSmallEnvelope
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 把实际坏列移回 K 内

若被检验的图本身在 K，则只需检验 K 内部可数的支撑集。
在 K 内重建整个代表板和边关系，下降列用 K 自己的 DC；
向背景返回的是实际的坍塌映射，不是假定两个模型有同样的可数子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v

section Image

variable {M : Structure.{u}} {N : Structure.{v}}
  (h : M.Models KP) (e : Extensional N)
  (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
include h e inj full

/-- 不要求图额外的函数性或满射性；有序对自身给出所有无界证人的来源。 -/
theoremₛ dj_ext_edge_image_l {κ r p q : M.Domain} :
    Dj_ext_edge_d κ r p q ↔ Dj_ext_edge_d (j κ) (j r) (j p) (j q) := by
  have edge (a b F : M.Domain) : Rd_entry_d a b F ↔ Rd_entry_d (j a) (j b) (j F) :=
    image_entry_iff_l j inj full (KP.exists_pair h) e a b F
  constructor
  · rintro ⟨f,ξ,g,η,E,F,t,s,b,v,low⟩
    refine ⟨j f,j ξ,j g,j η,j E,j F,image_kpair_l j full t,image_kpair_l j full s,
      (edge _ _ _).mp b,(edge _ _ _).mp v,?_⟩
    intro x xk y yk xy
    obtain ⟨x',xx,rfl⟩ := (full κ _).mp xk
    obtain ⟨y',yy,rfl⟩ := (full κ _).mp yk
    obtain_dep ⟨u,w,xu,yw,uw⟩ := low x' xx y' yy ((edge _ _ _).mpr xy)
    exact ⟨j u,j w,(edge _ _ _).mp xu,(edge _ _ _).mp yw,(full w _).mpr ⟨u,uw,rfl⟩⟩
  · rintro ⟨f,ξ,g,η,E,F,t,s,b,v,low⟩
    obtain ⟨f',ξ',t',rfl,rfl⟩ := image_kpair_pull_l h e j inj full t
    obtain ⟨g',η',s',rfl,rfl⟩ := image_kpair_pull_l h e j inj full s
    obtain ⟨E',F',b',rfl,rfl⟩ := image_entry_pull_l h e j inj full b
    refine ⟨f',ξ',g',η',E',F',t',s',b',(edge _ _ _).mpr v,?_⟩
    intro x xk y yk xy
    obtain_dep ⟨u,w,xu,yw,uw⟩ := low (j x) ((full κ _).mpr ⟨x,xk,rfl⟩)
      (j y) ((full κ _).mpr ⟨y,yk,rfl⟩) ((edge _ _ _).mp xy)
    obtain ⟨_,u',_,_,rfl⟩ := image_entry_pull_l h e j inj full xu
    obtain ⟨_,w',_,_,rfl⟩ := image_entry_pull_l h e j inj full yw
    obtain ⟨a,aw,eq⟩ := (full w' _).mp uw
    exact ⟨u',w',(edge _ _ _).mpr xu,(edge _ _ _).mpr yw,inj eq ▸ aw⟩

/-- 读边的全称语句也绝对：左向从旧集合中的有序对恢复两个端点，
右向从载体恢复它们。 -/
theoremₛ dj_ext_read_image_l {κ r D R : M.Domain}
    (read : ∀ p q, Rd_entry_d p q R ↔ M.mem p D ∧ M.mem q D ∧ Dj_ext_edge_d κ r p q) :
    ∀ p q, Rd_entry_d p q (j R) ↔ N.mem p (j D) ∧ N.mem q (j D) ∧
      Dj_ext_edge_d (j κ) (j r) p q := by
  intro p q
  constructor
  · intro pq
    obtain ⟨p',q',pq',rfl,rfl⟩ := image_entry_pull_l h e j inj full pq
    obtain ⟨pd,qd,edge⟩ := (read _ _).mp pq'
    exact ⟨(full _ _).mpr ⟨_,pd,rfl⟩,(full _ _).mpr ⟨_,qd,rfl⟩,
      (dj_ext_edge_image_l h e j inj full).mp edge⟩
  · rintro ⟨pd,qd,edge⟩
    obtain ⟨p',pd',rfl⟩ := (full D _).mp pd
    obtain ⟨q',qd',rfl⟩ := (full D _).mp qd
    exact (image_entry_iff_l j inj full (KP.exists_pair h) e _ _ _).mp
      ((read _ _).mpr ⟨pd',qd',(dj_ext_edge_image_l h e j inj full).mpr edge⟩)

end Image

variable {M : Structure.{u}} {ω κ r : M.Domain}

/-- 一列实项的第二坐标组成一个内部可数集；不用选择把外部枚举塞进 K。 -/
theoremₛ dj_term_sequence_range_l (Z : M.Models ZF) (hw : M.IsOmega ω) {D G d S}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D G d) (seq : Fn0_d ω D S) :
    ∃ U, M.MemberSubset U d ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) U ω ∧
      ∀ n p, Rd_entry_d n p S → ∃ f z, M.mem f G ∧ M.mem z U ∧ KPair_d M p f z := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtainₛ T,tn,coords := ⟪n ∈ ω ↦ z ∈ d | z ∈ d ∧ ∃ p, rd_entry0_sat_l(n,p,S) ∧
    ∃ f ∈ G, kpair0_sat_l(p,f,z)⟫ using I
  case total =>
    intro n nw
    obtain_dep ⟨p,pd,np⟩ := seq.2.1 n nw
    obtain_dep ⟨f,fg,z,zd,tag⟩ := (prod p).mp pd
    exact ⟨z,zd,p,np,f,fg,tag⟩
  case unique =>
    rintro n _ x y ⟨_,p,np,_,_,tag⟩ ⟨_,q,nq,_,_,tag'⟩
    exact (kpair_injective_l M ((fn0_function_l k seq).1.2 n p q np nq ▸ tag) tag').2
  obtainₛ U,ran := ⟪ranₛ(T)⟫ via tn
  have size := ZF.range_size_l I Z (hw.isOrdinal k)
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) tn ran
  refine ⟨U,?_,size,?_⟩
  · intro z zu
    obtain ⟨_,nz⟩ := (ran z).mp zu
    exact tn.output_mem_of_pairMember nz
  · intro n p np
    obtain ⟨nw,pd⟩ := seq.bound_l np
    obtain_dep ⟨f,fg,z,zd,tag⟩ := (prod p).mp pd
    exact ⟨f,z,fg,(ran z).mpr ⟨n,(coords n z).mpr ⟨nw,zd,p,np,f,fg,tag⟩⟩,tag⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

/-- 在同一对象模型内，可数支撑上的各代表板良基即得整板良基。 -/
theoremₛ dj_ext_board_wf_l {d D G R}
    (prod : M.IsCartesianProduct I D G d)
    (read : ∀ p q, Rd_entry_d p q R ↔ M.mem p D ∧ M.mem q D ∧ Dj_ext_edge_d κ r p q)
    (small : ∀ ⦃U X Y⦄, M.MemberSubset U d → M.CardinalLessOrEqual I U ω →
      M.IsCartesianProduct I X G U →
      (∀ p q, Rd_entry_d p q Y ↔ M.mem p X ∧ M.mem q X ∧ Dj_ext_edge_d κ r p q) →
      Wf_rel_d X Y) : Wf_rel_d D R := by
  apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
  intro S seq drop
  obtain_dep ⟨U,sub,size,terms⟩ := dj_term_sequence_range_l Z hw prod seq
  obtainₛ X,sq := ⟪G ×ₖ U⟫
  obtainₛ Y,_rel,edge := ⟪p,q ∈ X | Dj_ext_edge_d(κ,r,p,q)⟫ using I
  have keep {n p} (np : Rd_entry_d n p S) : M.mem p X := by
    obtain_dep ⟨f,z,fg,zu,tag⟩ := terms n p np
    exact (sq p).mpr ⟨f,fg,z,zu,tag⟩
  have fn : Fn0_d ω X S := seq.retarget_l (fun _ _ np => keep np)
  exact wf_no_desc_l Z hw (small sub size sq edge) fn
    (fun n m p q mn np mq => (edge q p).mpr ⟨keep mq,keep np,
      ((read q p).mp (drop n m p q mn np mq)).2.2⟩)

local_alias "K" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)

/-- 图在 K 中时，K 内部可数的支撑就足以检验全长良基性。
不要求背景中的每个可数支撑本身属于 K 或有任何小覆盖。 -/
theoremₛ dj_long_wf_core_l {o d : K.Domain} (ho : K.IsOmega o)
    (ck : Dj_core_d k ω κ) (cr : Dj_core_d k ω r)
    (small : ∀ ⦃U : K.Domain⦄, K.MemberSubset U d → K.CardinalLessOrEqual J U o →
      Dj_long_wf_d k ω κ r U.val) :
    Dj_long_wf_d k ω κ r d.val := by
  intro A G B R ca ta ka sp prod edge
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  obtain_dep ⟨G₀,stock,cg⟩ := dj_core_stock_l C hw ck ca
  have eq : G = G₀ := Z.1.eq_of_same_members G G₀ fun f => (sp f).trans (stock.read f).symm
  let g : K.Domain := ⟨G,eq.symm ▸ cg⟩
  let m : K.Domain := ⟨κ,ck⟩
  let j : K.Domain := ⟨r,cr⟩
  obtainₛ D,sq := ⟪g ×ₖ d⟫ via l
  obtainₛ T,_rel,read := ⟪p,q ∈ D | Dj_ext_edge_d(m,j,p,q)⟫ using J
  have square {E v : K.Domain} (ss : K.IsCartesianProduct J E g v) :
      M.IsCartesianProduct I E.val G v.val := by
    have raw := image_product_l (hEM := l.1) (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
      e im.inj im.full ss
    exact raw
  have wf : Wf_rel_d D T := by
    apply dj_ext_board_wf_l cm ho sq read
    intro U X Y sub size trial test
    have check := small sub size
    exact image_wf_reflect_l e im.full (check ca ta ka sp (square trial)
      (dj_ext_read_image_l l Z.1 e im.inj im.full test))
  obtain_dep ⟨V,F,iso⟩ := wc_map_exists_l W wf
  have up := (wc_image_l W.1 Z.1 e im.inj im.full iso).well_founded_l k
  have same : B = D.val := Z.1.eq_of_same_members _ _ fun p => (prod p).trans (square sq p).symm
  have test := dj_ext_read_image_l l Z.1 e im.inj im.full read
  intro U sub ne
  obtain_dep ⟨p,pu,least⟩ := up U (fun q qu => same ▸ sub q qu) ne
  refine ⟨p,pu,fun q qu qp => least q qu ?_⟩
  exact (test q p).mpr ⟨same ▸ sub q qu,same ▸ sub p pu,((edge q p).mp qp).2.2⟩

end YesMetaZFC.SetTheory.InnerModel
