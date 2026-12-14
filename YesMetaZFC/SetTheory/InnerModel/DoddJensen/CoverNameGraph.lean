import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaPairs

/-! # 实际有效名域和读值满射均属于 K

只从 C 的元素有名字出发；下层 B 的名字可以冗余，甚至准名字原本
可以有多个读值。先在 B 内检测唯一性，再将 C 上的真值表限制到 D。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω H S d V : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_core_d.amen_table_l (hw : M.IsOmega ω) (cs : Dj_core_d k ω S)
    {a A} (oa : M.IsOrdinal a) (lh : Ja_value_d A a H) (ch : Dj_core_d k ω H) (dst : Spred_d I d H S V)
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := V) dst.1.2.1) n) :
    ∃ P, Dj_core_d k ω P ∧ M.IsSetRelationOn I P H ∧
      ∀ x y : (smdl_structure_l I (R := V) dst.1.2.1).Domain,
        Rd_entry_d x.val y.val P ↔ Formula.satisfies ((ρ.push x).push y) φ := by
  obtain_dep ⟨B,sq⟩ := KP.kprod_exists_l k H H
  obtain ⟨ψ,ds,cc,read⟩ := dj_sigma_pairs_l Z hp cp
  obtain_dep ⟨P,core,sub,cut⟩ :=
    cs.amen_cut_l Z hw ch (ja_value_trans_l K lh) dst (ch.product_l Z hw ch sq) ds cc ρ
  obtain ⟨rel,ok⟩ := read dst (ja_value_trans_l K lh) (ja_value_closed_l K oa lh).1 ρ sq sub cut
  exact ⟨P,core,rel,fun x y => ok x y x.property y.property⟩

variable {X Y U : M.Domain}

/-- 在 K 内从一张可能多值的表切出单值的满域部分。 -/
theoremₛ Dj_core_d.restrict_names_l (hw : M.IsOmega ω) (cx : Dj_core_d k ω X)
    (cy : Dj_core_d k ω Y) (cu : Dj_core_d k ω U)
    (only : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ ∀ z, M.mem z Y → (Rd_entry_d x z U ↔ z = y)) :
    ∃ f, Dj_core_d k ω f ∧ Fn0_d X Y f ∧
      ∀ x, M.mem x X → ∀ y, M.mem y Y → (Rd_entry_d x y f ↔ Rd_entry_d x y U) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ξ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  have read x y : φ.denote ξ x y ↔ Rd_entry_d x y U := by
    simp only [schema_read,φ,rd_entry0_sat_l Z.1]
    rfl
  have uniq x (hx : M.mem x X) y z (hy : M.mem y Y) (hz : M.mem z Y) (xy : Rd_entry_d x y U) (xz : Rd_entry_d x z U) : y = z := by
    obtain_dep ⟨_,_,law⟩ := only x hx
    exact ((law y hy).mp xy).trans ((law z hz).mp xz).symm
  obtain_dep ⟨f,cf,fn,ok⟩ := cx.graph_l Z hw cy φ ξ (fun _ => cu) (by
    intro x hx
    obtain_dep ⟨y,hy,law⟩ := only x hx
    exact ⟨y,hy,(read x y).mpr ((law y hy).mpr rfl)⟩)
    (fun x hx y z hy hz a b => uniq x hx y z hy hz ((read x y).mp a) ((read x z).mp b))
  refine ⟨f,cf,fn,fun x hx y hy => ⟨fun a => (read x y).mp (ok x y a),fun xy => ?_⟩⟩
  obtain_dep ⟨z,hz,xz⟩ := fn.2.1 x hx
  exact (uniq x hx z y hz hy ((read x z).mp (ok x z xz)) xy) ▸ xz

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω A α c C ρ p β B Q d R P S D G : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
  (hρ : Ra_pr1_d k ω c C ρ) (h : Ra_r1_d k ω A α c C ρ p β B Q d R)
  (hs : Spred_d I c C P S) (pc : M.mem p C)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
local_alias "L" => smdl_structure_l I (R := R) h.model.1.2.1


include hw oa hC hρ pc in
/-- 同一主码参数 p 的读式只需能唯一命名每个值，不预先要求真值表属于 K。 -/
theoremₛ Ra_r1_d.presentation_l (wr : M.mem ω ρ) (amen : Ra_closed_d P C)
    (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    {σ : Formula 1 3} (ds : Pr_sigma1_d σ) (cs : σ.FreeClosed)
    (names : ∀ x, M.mem x C → ∃ t, M.mem t B ∧ Finite_d I ω t ∧ M.MemberSubset t ρ ∧
      ∀ ξ : Env N 3, (ξ.bound 1).val = t → (ξ.bound 2).val = p →
        (Formula.satisfies ξ σ ↔ (ξ.bound 0).val = x)) :
    ∃ D G, Dj_names_d k ω h.model hs D G ∧
      ∀ x : L.Domain, M.mem x.val D →
        (Finite_d I ω x.val ∧ M.MemberSubset x.val ρ) ∧
          ∀ y : N.Domain, Rd_entry_d x.val y.val G ↔
            Dj_read_name_d N σ ⟨p,pc⟩ ⟨x.val,h.initial _ x.property⟩ y := by
  have cc := ca.jensen_l Z hw oa hC
  have cb := ca.jensen_l Z hw h.index.1 h.level
  have cq := h.code.amen_core_l Z hw oa hC cc cp hs amen hρ.1
    (fun i ir => h.initial i ((h.height i).mp ir).1) pc
  have q := h.legal_names_l Z hw oa hC hρ hs pc wr ds cs
  obtain ⟨n,θ,ξ,dθ,cθ,test⟩ := q.unary_l
  obtain_dep ⟨D,cd,db,domain⟩ :=
    cq.amen_cut_l Z hw cb (ja_value_trans_l K h.level) h.model cb dθ cθ ξ
  let u : N.Domain := ⟨p,pc⟩
  let inc : L.Domain → N.Domain := fun x => ⟨x.val,h.initial _ x.property⟩
  have valid (x : L.Domain) : M.mem x.val D ↔
      (Finite_d I ω x.val ∧ M.MemberSubset x.val ρ) ∧
        ∃ y, ∀ z, Dj_read_name_d N σ u (inc x) z ↔ z = y :=
    (domain x).trans ((and_iff_right x.property).trans (test x))
  let τ : Env N 1 := ⟨fun _ => u,fun _ => u⟩
  obtain_dep ⟨U,cu,_,table⟩ := cp.amen_table_l Z hw oa hC cc hs ds cs τ
  have read (x : L.Domain) (z : N.Domain) :
      Rd_entry_d x.val z.val U ↔ Dj_read_name_d N σ u (inc x) z :=
    (table (inc x) z).trans (Formula.closed_env_l _ cs
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))
  obtain_dep ⟨G,cg,fn,sel⟩ := cd.restrict_names_l Z hw cc cu (by
    intro x xd
    let t : L.Domain := ⟨x,db x xd⟩
    obtain ⟨y,law⟩ := ((valid t).mp xd).2
    exact ⟨y.val,y.property,fun z zc => (read t ⟨z,zc⟩).trans ((law ⟨z,zc⟩).trans
      ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩)⟩)
  refine ⟨D,G,h.names_l Z hw oa hC hρ hs pc ds cs cd cg db fn ?_
    (q.iff_l fun x => (valid (x 0)).symm)
    (fun x xd => ((valid ⟨x,db x xd⟩).mp xd).1) ?_,
    fun x xd => ⟨((valid x).mp xd).1,fun y => (sel _ xd _ y.property).trans (read x y)⟩⟩
  · intro x xc
    obtain_dep ⟨t,tb,ft,tr,law⟩ := names x xc
    let v : L.Domain := ⟨t,tb⟩
    have eq (z : N.Domain) : Dj_read_name_d N σ u (inc v) z ↔ z = ⟨x,xc⟩ :=
      (law _ rfl rfl).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    have td := (valid v).mpr ⟨⟨ft,tr⟩,⟨x,xc⟩,eq⟩
    exact ⟨t,td,(sel t td x xc).mpr ((read v ⟨x,xc⟩).mpr ((eq ⟨x,xc⟩).mpr rfl))⟩
  · intro x y xd xy
    obtain ⟨v,law⟩ := ((valid x).mp xd).2
    obtain rfl : y = v := (law y).mp ((read x y).mp ((sel _ xd _ y.property).mp xy))
    exact law

end YesMetaZFC.SetTheory.InnerModel
