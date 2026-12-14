import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 同 κ 与 κ² 码的活跃原层读表

把原壳上的内部下降链良基性实际用于活跃层所有 Σ₁ 代表。
这里不假定该测度是层本身的元素，也不要求原壳与活跃层互含。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ R X L Y α c E j τ : M.Domain}
variable (Z₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l Z₀
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 非同谓词的旧壳只提供临界点上的码、原图与长良基性。 -/
theoremₛ Ra_pr1_d.active_power_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E)
    (kx : M.mem κ X) (proj : Ra_pr1_d k ω c X τ) (kp : M.mem κ τ)
    (lim : M.IsLimitOrdinal κ) (old : ∀ x, M.mem x X → Ra_bounded_d κ x → M.mem x L)
    (back : ∀ x, M.mem x L → Ra_bounded_d κ x → M.mem x X)
    (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cx : Dj_core_d k ω X) (cr : Dj_core_d k ω R) :
    ∃ G T F m, Dj_sigma_pool_d k ω κ c X G ∧
      Dj_color_table_d k ω κ R L δ Y j src G T F m ∧ Dj_bounded_map_d X T m := by
  have tx := ja_value_trans_l K lx
  have sk : M.MemberSubset κ X := tx κ kx
  have ax := ja_value_closed_l K oa lx
  obtain_dep ⟨G,pool⟩ := dj_sigma_pool_l Z (ω := ω) (κ := κ) (c := c) (X := X)
  obtain_dep ⟨T,F,col⟩ := wf.sigma_raw_l Z₀ hw oa lx src cx cr kx pool
  have reindex : Dj_projectable_d κ L X G := fun p f pl fp fg =>
    pool.reindex_l Z hw oa lx src sk (L := X) (fun _ h => h)
      p f (back _ pl (dj_active_function_l k fp)) fp fg
  have real : Dj_real_d k κ L δ δ Y j X G T F :=
    ⟨pool.active_extender_l Z hw oa lx src kx proj kp lim old s kd,reindex,
      pool.distinguish_l Z hw oa lx src sk,col⟩
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xh =>
    pool.constant_l Z hw oa lx src sk xh)
  have trc : Dj_table_trace_d k src κ L G :=
    pool.table_trace_l Z hw oa lx (low := src) ax proj kp (fun x hx b => old x hx (.inl b)) sk
  have pick : Dj_table_uniform_d k src κ G := fun {_} h hg {_} hp cp all =>
    pool.uniform_l Z hw oa lx src sk h hg hp cp all
  let p : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
  have dd : p.IsDelta0 := .atom ..
  have closed : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  obtain_dep ⟨u,ug,res⟩ := pool.witness_l Z hw oa lx src sk (P := fun i a => i.val = a.val)
    ((dj_amen_pure_l Z lx src dd closed).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    (fun i _ => ⟨i,rfl⟩)
  have uid i (ik : M.mem i κ) : Rd_entry_d i i u := by
    obtain_dep ⟨x,xc,ix⟩ := (real.functions u ug).2.1 i ik
    have e : i = x := res ⟨i,sk _ ik⟩ ⟨x,xc⟩ ix
    exact e.symm ▸ ix
  have choice := real.active_choice_l Z (src := src) pick trc (fun x hl b => back x hl (.inl b))
    sk ug uid main tx
  refine ⟨G,T,F,m,pool,⟨real,choice,main,fun _ hg =>
    pool.core_l Z hw oa lx src cx cr kx hg,⟨u,ug,uid⟩,trc,pick,?_⟩,
    tx,real.trans_l Z,main.1,real.principal_delta_l Z main choice⟩
  intro a V desc
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 src desc
  exact pick

end YesMetaZFC.SetTheory.InnerModel
