import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbe
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitMeasure

/-! # 逐代表传递到真实的单测度层

沿用有界正规性和相对超滤测试，但不要求任一目标函数来自某个常值像。
每个待测回归函数仅需在目标本身的一份传递小域里。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R D D' E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1


private theoremₛ dj_active_box_l (Z : M.Models ZF) {Y d S}
    (level : Ra_level_d S Y) (dy : M.mem d Y) {n} (x : Fin n → {z // M.mem z Y}) :
    ∃ B, M.mem B Y ∧ M.TransitiveSet B ∧ M.mem d B ∧ ∀ i, M.mem (x i).val B := by
  obtain_dep ⟨a, oa, ha⟩ := level
  let k := ZF.modelsKP Z
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa ha).1
  obtain_dep ⟨L, hL, tl, hD⟩ := ja_transitive_enclosure_l Z ha dy
  obtain_dep ⟨B, hB, tb, inc, put⟩ := rd_finite_enclosed_l k cl hL tl (List.ofFn fun i => (x i).val) (by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact ja_transitive_enclosure_l Z ha (x i).property)
  exact ⟨B, hB, tb, inc d hD, fun i => put _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩


variable (push : Dj_table_push_d k src dst m) (st : Dj_stage_d D X R)
  (s : Dj_bounded_map_d X T m) (dd : Rd_entry_d D D' m) (level : Ra_level_d S T)
include push st s dd level

private theoremₛ dj_active_ultra_l : Sf_ultra_d T D' S := by
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have cl := (ja_value_closed_l K oa lx).1
  have dt := (s.graph.bound_l dd).2
  have window {n} (y : Fin n → {z // M.mem z T}) :
      ∃ B A Q, Dj_local_ultra_d D' B A Q ∧ (∀ i, M.mem (y i).val B) ∧
        Ra_cut_d S B A ∧ M.MemberSubset Q S := by
    obtain_dep ⟨B,bt,tb,db,inside⟩ := dj_active_box_l Z level dt y
    obtain_dep ⟨U,W,cut,sub,ok⟩ := push.probe_l Z st s.target dt dd
      Dj_local_ultra_d (φ := dj_local_ultra_m (.bound 4) (.bound 3) (.bound 1) (.bound 0))
      (dj_local_ultra_delta_l ..) (dj_local_ultra_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
      (fun ρ => dj_local_ultra_sat_l ρ _ _ _ _) (fun b bx tr _ => by
        obtain_dep ⟨e,he⟩ := rd_step_exists_l k b
        obtain_dep ⟨l,hl⟩ := rd_step_exists_l k e
        have ex := rd_step_closed_l k cl bx tr he
        have ll := rd_step_closed_l k cl ex (rd_step_transitive_l Z.1 tr he) hl
        exact ⟨l,ll,fun _ _ => dj_local_ultra_l Z s.source bx ll st.ultra he hl⟩)
      bt tb db
    exact ⟨B,U,W,ok,inside,cut,sub⟩
  have marked x (hx : M.mem x S) := dst.2.1 x hx
  have top : M.mem D' S := by
    let ρ : Env N 1 := ⟨fun _ => ⟨D,st.index⟩,fun _ => ⟨D,st.index⟩⟩
    let η : Env P 1 := ⟨fun _ => ⟨D',dt⟩,fun _ => ⟨D',dt⟩⟩
    let φ : Formula 1 2 := .mem (.bound 1) (.bound 1)
    have hp : Pr_sigma1_d φ := .bounded (.predicate _)
    have sat := push hp ⟨rfl,rfl⟩ ρ η (fun _ => dd) (fun _ =>
      (Formula.satisfies_mem_iff ..).mpr ((spred_read_l I k src D D).1.mpr st.ultra.base.top))
      ⟨D',dt⟩
    exact (spred_read_l I k dst D' D').1.mp ((Formula.satisfies_mem_iff ..).mp sat)
  have single x (hx : M.mem x S) : M.MemberSubset x D' ∧ ∃ t, M.mem t x := by
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := window (fun _ : Fin 1 => ⟨x, marked x hx⟩)
    have ⟨sub, ne⟩ := spec.1 x (trace.2 x (inside 0) hx)
    exact ⟨sub, ne.imp fun _ ht => ht.1⟩
  have pair x y (hx : M.mem x T) (hy : M.mem y T) :=
    window (Fin.cases ⟨x, hx⟩ (fun _ : Fin 1 => ⟨y, hy⟩))
  refine ⟨⟨fun x hx => (single x hx).1, top, ?_⟩, fun x hx => (single x hx).2, ?_, ?_⟩
  · intro x y hx hy
    obtain_dep ⟨B, A, N, spec, inside, trace, sub⟩ := pair x y (marked x hx) (marked y hy)
    obtain_dep ⟨z, hz, zx, zy⟩ := spec.2.1 x (trace.2 x (inside 0) hx) y (trace.2 y (inside 1) hy)
    exact ⟨z, sub z hz, zx, zy⟩
  · intro x y hx hy yd xy
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := pair x y (marked x hx) hy
    exact (trace.1 y (spec.2.2.1 x (trace.2 x (inside 0) hx) y (inside 1) yd xy)).2
  · intro x y hx xd hy comp
    obtain_dep ⟨B, A, N, spec, inside, trace, _⟩ := pair x y hx hy
    exact (spec.2.2.2 x (inside 0) y (inside 1) xd (fun t ht => ((comp t).mp ht).1)
      (fun t ht => (comp t).trans (and_iff_right ht))).imp (fun h => (trace.1 x h).2) (fun h => (trace.1 y h).2)


/-- 从有界图、真谓词的一量词推送及目标相对层，构造完整的可迭代输入。 -/
theoremₛ Dj_table_push_d.active_stage_l : Dj_stage_d D' T S := by
  have dt := (s.graph.bound_l dd).2
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have cl := (ja_value_closed_l K oa lx).1
  refine ⟨level,s.ordinal_l Z dd st.ordinal,dt,dj_active_ultra_l Z (src := src) (dst := dst) push st s dd level,?_,?_⟩
  · intro A f hA hf fn reg
    let y : Fin 2 → {z // M.mem z T} := Fin.cases ⟨A,dst.2.1 A hA⟩ (fun _ => ⟨f,hf⟩)
    obtain_dep ⟨B,bt,tb,db,inside⟩ := dj_active_box_l Z level dt y
    obtain_dep ⟨U,W,cut,sub,ok⟩ := push.probe_l Z st s.target dt dd
      Dj_local_normal_d (φ := dj_local_normal_m (.bound 4) (.bound 3) (.bound 1) (.bound 0))
      (dj_local_normal_delta_l ..) (dj_local_normal_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
      (fun ρ => dj_local_normal_sat_l Z.1 ρ _ _ _ _) (fun b bx tr db' => by
        obtain_dep ⟨l,ll,fib⟩ := rt_fibers_l k cl bx tr
        exact ⟨l,ll,fun _ _ => dj_local_normal_l k s.source tr bx db' ll st.ultra st.normal fib⟩)
      bt tb db
    have fn' : Fn0_d D' B f :=
      fn.retarget_l (fun i v iv => (rd_entry_transitive_l tb (inside 1) iv).2)
    obtain_dep ⟨v,hv,E,hE,spec⟩ := ok A (cut.2 A (inside 0) hA) f (inside 1) fn'
      (fun i hi y _ e => reg i y hi e)
    exact ⟨v,E,hv,sub E hE,spec⟩
  · obtain_dep ⟨B,bt,tb,db,_⟩ := dj_active_box_l Z level dt (fun _ : Fin 1 => ⟨D',dt⟩)
    obtain_dep ⟨U,W,_,sub,ok⟩ := push.probe_l Z st s.target dt dd
      (fun i _ _ w => Dj_local_tails_d i w) (φ := dj_local_tails_m (.bound 4) (.bound 0))
      (.forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))) (dj_local_tails_m_freeClosed _ _ rfl rfl)
      (fun ρ => dj_local_tails_sat_l ρ _ _) (fun b bx tr db' => by
        obtain_dep ⟨l,ll,pool⟩ := dj_tail_pool_l k cl bx tr db'
        exact ⟨l,ll,fun _ _ _ hn => dj_local_tails_l s.source ll st.ultra hn st.tails pool⟩)
      bt tb db
    intro x hx
    obtain_dep ⟨A,hA,spec⟩ := ok x hx
    exact ⟨A,sub A hA,spec⟩

end YesMetaZFC.SetTheory.InnerModel
