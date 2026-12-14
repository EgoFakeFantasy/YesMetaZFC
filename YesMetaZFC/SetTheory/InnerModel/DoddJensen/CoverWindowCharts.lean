import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSupply
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary

/-! # 非空小窗的内部初等图

不能仅因 j 传有界式就把其任意限制当成内部全初等。这里在
选壳前为每个可能的目标子域备好原有的有限行真值图，入壳后
再用窗口的整集像把它回拉。没有使用外部良基性解码程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw


variable (kp : M.Models KP) in
private set_predicate Dj_window_chart_d / dj_window_chart_m (ω μ Y D) in M
    using kp, kp.1, (kp_pair_l kp) :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(D,μ) ∧
    ((∃ y, y ∈ Y) → ∃ P L G A K U d S,
      Formula.satisfies_isCartesianProduct_iff(P,ω,ω) ∧
      Formula.satisfies_isCartesianProduct_iff(L,ω,P) ∧ scode_sat_l(ω,G) ∧
      Formula.satisfies_isTransitive_iff(A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,μ) ∧
      ω ∈ A ∧ L ∈ A ∧ G ∈ A ∧ smem_sat_l(d,Y,S) ∧ sft_truth_sat_l(ω,Y,S,L,G,K,U) ∧
      A ∈ D ∧ K ∈ D ∧ U ∈ D)⟫

theoremₛ dj_window_charts_l (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
    (F : M.Domain) (extra : M.CardinalLessOrEqual I E μ) :
    ∃ E₁, M.CardinalLessOrEqual I E₁ μ ∧ M.MemberSubset E E₁ ∧
      ∀ {κ B j : M.Domain} {Φ : List Lr_formula}, Dj_hull_map_d k ω μ δ κ B j Φ →
        (∀ y, M.mem y E₁ → ∃ x, Rd_entry_d x y j) →
        ∀ X Y, Rd_entry_d X Y j → M.MemberSubset Y F → (∃ x, M.mem x X) →
          Dj_elementary_d k ω X Y j := by
  obtainₛ T,pow := ⟪𝒫(F)⟫
  let φ : BinarySchema 2 := ⟨closedₛ dj_window_chart_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => μ),fun _ => ω⟩
  have read Y D : φ.denote ρ Y D ↔ Dj_window_chart_d k ω μ Y D :=
    readₛ dj_window_chart_sat_l k ..
  have total Y (_ : M.mem Y T) : ∃ D, φ.denote ρ Y D := by
    by_cases ne : ∃ y, M.mem y Y
    · obtain_dep ⟨D,small,_,chart⟩ := dj_chart_reserve_l C hw inf hd ne extra
      exact ⟨D,(read Y D).mpr ⟨small,fun _ => chart⟩⟩
    · exact ⟨E,(read Y E).mpr ⟨extra,fun yes => (ne yes).elim⟩⟩
  obtain_dep ⟨E₁,small,sub,guard⟩ := dj_window_supply_l C hw inf T φ ρ total extra
  refine ⟨E₁,small,sub,?_⟩
  intro κ B j Φ g hit X Y xy yf ne
  obtain_dep ⟨D,test,all⟩ := guard g hit Y ((pow Y).mpr yf) ⟨X,xy⟩
  obtain ⟨sm,table⟩ := (read Y D).mp test
  have yn : ∃ y, M.mem y Y := by
    obtain_dep ⟨x,xx⟩ := ne
    obtain_dep ⟨y,e⟩ := g.toLr_map_d.value_l (g.trans X (g.toLr_map_d.src_l xy) x xx)
    exact ⟨y,(g.toLr_map_d.mem_l Z hw e xy).mp xx⟩
  have chart : Dj_chart_d k ω μ Y D := table yn
  exact chart.elementary_l C hw g (all sm) xy ne

end YesMetaZFC.SetTheory.InnerModel
