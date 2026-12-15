import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandLiftTrace

/-! # 不把无解行的默认值当作合法名 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

variable {P G C : M.Domain}
variable {src : Spred_d I c H P R} {dst : Spred_d I d C Q S}
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1
local_alias "Tgt" => smdl_structure_l I (R := S) dst.1.2.1
local_alias "X₀" => {x // M.mem x H}
local_alias "Y₀" => {y // M.mem y C}
variable (dec : Dj_band_read_d k src dst D F)
  (fn : ∀ g, M.mem g G → Fn0_d κ H g)
  (chart : ∀ h, M.mem h U ↔ Fn0_d κ C h ∧ ∃ g, M.mem g G ∧
    ∀ i, M.mem i κ → ∃ y, M.mem y C ∧ ∃ x, M.mem x H ∧
      Rd_entry_d i y h ∧ Rd_entry_d i x g ∧ Rd_entry_d x y F)

include dec fn chart

variable (con : ∀ a, M.mem a H → ∃ g, M.mem g G ∧ Rs_const_d κ a g)
include con

/-- 即使存在性在某些坐标失败，也要在这些坐标实际选出合法名。
对该存在性取负号的读名分支，仅用于保证这些坐标可以回译。 -/
theoremₛ Dj_band_read_d.band_read_select_l (part : Dj_band_select_d k src κ G)
    {n} (h : Fin n → M.Domain) (hu : ∀ a, M.mem (h a) U)
    {V : (Fin (n+1) → Y₀) → Prop} (p : Dj_query_d Tgt V) :
    ∃ a, M.mem a U ∧ ∀ i, M.mem i κ → ∀ u : Fin n → Y₀,
      (∀ r, Rd_entry_d i (u r).val (h r)) → (∃ y, V (Fin.cases y u)) →
      ∃ y : Y₀, Rd_entry_d i y.val a ∧ V (Fin.cases y u) := by
  obtain ⟨g,gg⟩ := Classical.axiomOfChoice (fun i => dec.band_origin_l Z fn chart (hu i))
  obtain ⟨T,q,yes⟩ := dec.read p true
  obtain ⟨L,l,no⟩ := dec.read p.exists_l false
  let Goal (x : Fin (n+1) → X₀) := M.mem (x 0).val D ∧ (T x ∨ L (fun j => x j.succ))
  have ask : Dj_query_d N Goal :=
    (dec.legal.rename_l (fun _ => (0 : Fin (n+1)))).conj_l (q.band_either_l (l.rename_l Fin.succ))
  obtain_dep ⟨v,vg,pick⟩ := part.band_query_l Z src con g (fun a => (gg a).1) ask
  have rule i (ik : M.mem i κ) (u : Fin n → Y₀) (iu : ∀ r, Rd_entry_d i (u r).val (h r)) :
      ∃ x : X₀, Rd_entry_d i x.val v ∧ M.mem x.val D ∧
        ∀ y : Y₀, Rd_entry_d x.val y.val F → (∃ z, V (Fin.cases z u)) → V (Fin.cases y u) := by
    obtain ⟨r,dr⟩ := Classical.axiomOfChoice fun a => (gg a).2.1.2.1 i ik
    let w : Fin n → X₀ := fun a => ⟨r a,dec.sub _ (dr a).1⟩
    have rel a : M.mem (w a).val D ∧ Rd_entry_d (w a).val (u a).val F :=
      ⟨(dr a).1,((gg a).2.2 i ik _ (dr a).2 _ (u a).property).mp (iu a)⟩
    have law (x : X₀) (xd : M.mem x.val D) (y : Y₀) (xy : Rd_entry_d x.val y.val F) :
        T (Fin.cases x w) ↔ V (Fin.cases y u) :=
      yes _ _ (Fin.cases ⟨xd,xy⟩ rel)
    have none : L w ↔ ¬ ∃ z, V (Fin.cases z u) := no w u rel
    have active : ∃ x : X₀, Goal (Fin.cases x w) := by
      by_cases hit : ∃ z, V (Fin.cases z u)
      · obtain ⟨z,t⟩ := hit
        obtain_dep ⟨x,xd,xz⟩ := dec.onto z.val z.property
        exact ⟨⟨x,dec.sub _ xd⟩,xd,.inl ((law _ xd z xz).mpr t)⟩
      · obtain ⟨z,zc⟩ := dst.1.2.1
        obtain_dep ⟨x,xd,_⟩ := dec.onto z zc
        exact ⟨⟨x,dec.sub _ xd⟩,xd,.inr (none.mpr hit)⟩
    obtain ⟨x,ix,xd,ok⟩ := pick i ik w (fun a => (dr a).2) active
    refine ⟨x,ix,xd,fun y xy hit => ?_⟩
    exact ok.elim ((law x xd y xy).mp) (fun bad => (none.mp bad hit).elim)
  have fh a := ((chart _).mp (hu a)).1
  have leg i x (ix : Rd_entry_d i x v) : M.mem x D := by
    have ik := ((fn v vg).bound_l ix).1
    obtain_dep ⟨y,iy⟩ := dj_point_coords_l fh ik
    let w : Fin n → Y₀ := fun a => ⟨y a,((fh a).bound_l (iy a)).2⟩
    obtain ⟨z,iz,zd,_⟩ := rule i ik w iy
    exact ((fn0_function_l k (fn v vg)).1.2 i z.val x iz ix) ▸ zd
  obtain_dep ⟨a,au,ev⟩ := dec.band_decode_l Z fn chart vg leg
  refine ⟨a,au,fun i ik u iu hit => ?_⟩
  obtain ⟨x,ix,xd,run⟩ := rule i ik u iu
  obtain_dep ⟨y,yc,xy⟩ := dec.fn.2.1 _ xd
  exact ⟨⟨y,yc⟩,(ev _ _ ix _ yc).mpr xy,run ⟨y,yc⟩ xy hit⟩

end YesMetaZFC.SetTheory.InnerModel
