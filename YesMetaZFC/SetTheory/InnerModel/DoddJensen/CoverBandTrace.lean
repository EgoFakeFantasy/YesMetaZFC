import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandCommon
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTableAccess

/-! # 把变支撑内迹拉回真正的低坐标域

对内域 s 上的集合，只需要它及外索引属于 E。分离只在 E 中进行。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Dj_frame_d.band_preimage_l (fr : Dj_frame_d k κ E δ F j)
    (fe : M.mem f E) (ff : Fn0_d κ s f) (te : M.mem t E) :
    ∃ J, M.mem J E ∧ M.MemberSubset J κ ∧
      ∀ i y, Rd_entry_d i y f → (M.mem i J ↔ M.mem y t) := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases t (fun _ => f),fun _ => f⟩
  have read i : φ.denote ρ i ↔ ∃ z, M.mem z t ∧ Rd_entry_d i z f := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨J,je,sep⟩ := fr.sep (fr.inject.1.input_mem_of_pairMember fr.move)
    φ ρ (Fin.cases te (fun _ => fe))
  refine ⟨J,je,fun i ij => ((sep i).mp ij).1,fun i y iy => ?_⟩
  constructor
  · intro ij
    obtain_dep ⟨z,zt,iz⟩ := (read i).mp ((sep i).mp ij).2
    exact ((fn0_function_l k ff).1.2 i z y iz iy) ▸ zt
  · exact fun yt => (sep i).mpr ⟨(ff.bound_l iy).1,(read i).mpr ⟨y,yt,iy⟩⟩

variable {G P ρ b : M.Domain}
variable (hw : M.IsOmega ω) (fr : Dj_frame_d k κ E δ F j)
  (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X) (ht : Ra_height_d η X)
  (xe : M.MemberSubset X E) (xh : M.MemberSubset X H) (ke : M.mem κ η)
  (kn : ∃ i, M.mem i κ) (oa : M.IsOrdinal α) (lh : Ja_value_d A α H)
  (src : Spred_d I c H P R) (amen : Ra_closed_d P H) (ah : M.mem A H)
  (proj : Ra_pr1_d k ω c H ρ) (low : M.MemberSubset η ρ)
  (old : ∀ t, M.mem t η → ∀ u, M.mem u H → M.MemberSubset u t → M.mem u E)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

include hw fr lim lx ht xe xh ke kn oa lh src amen ah proj low old

theoremₛ Dj_band_pool_d.band_trace_l (pool : Dj_band_pool_d k ω κ η c H E G) :
    Dj_table_trace_d k src κ E G := by
  intro n h hg φ hp cp
  obtain_dep ⟨s,e,U,se,ee,fe,sp,r,ru,cr⟩ :=
    pool.band_common_l Z hw fr lim lx ht xe xh ke kn oa lh src amen ah h hg
  have sk : M.MemberSubset s H :=
    fun i is => xh i (ja_value_ordinals_l K lim.1 lx i (lim.1.transitive s se i is))
  have test : Dj_table_trace_d k src s E U := sp.table_trace_l Z hw oa lh (low := src) amen proj (low s se) (old s se) sk
  obtain_dep ⟨t,te,_,read⟩ := test r ru hp cp
  obtain_dep ⟨J,je,jk,rule⟩ := fr.band_preimage_l Z ee fe te
  refine ⟨J,je,jk,fun i ik ξ v => ?_⟩
  obtain_dep ⟨y,ys,iy⟩ := fe.2.1 i ik
  exact (rule i y iy).trans (read y ys ξ (fun l =>
    ((cr l).value_l fe ((sp _).mp (ru l)).1 iy).mp (v l)))

end YesMetaZFC.SetTheory.InnerModel
