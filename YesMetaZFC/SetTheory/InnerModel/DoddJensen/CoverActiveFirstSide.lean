import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveAlignment
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerHeight

/-! # K 内首个收齐低部的层没有内部总界

在 K 内把一个假想的总界放回严格更早的层，再用该层的小性与
Cantor 对角相斥。向外只搬运具体集合之间的有界成员断言。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t Z₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Dj_low_level_d.no_bucket_l {F P b} (level : Dj_low_level_d k κ δ F P b Y V)
    (big : ¬ M.CardinalLessOrEqual I P κ) : ¬ Dj_collected_d Y κ := by
  rintro ⟨A,ay,all⟩
  obtain_dep ⟨a,ab,T,lt,at'⟩ := (ja_limit_l K level.limit level.level A).mp ay
  obtain_dep ⟨B,small,hits⟩ := level.small a ab T lt
  have sub : M.MemberSubset P B := by
    intro x xp
    obtain ⟨xk,xy⟩ := (level.subsets x).mp xp
    exact hits x xk (ja_value_trans_l K lt A at' x (all x xy xk))
  obtainₛ _,inc := ⟪P ↪ B⟫ using I via sub
  obtain_dep ⟨_,inj⟩ := small
  exact big (ZF.exists_compositionInjection Z I inc inj)

local_alias "Core" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "Wr" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP Wr
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_low_level_d.first_side_l {a b F A L G P : Core.Domain}
    (level : Dj_low_level_d l a b F P L A G)
    (pow : Core.IsPowerSetOf P a) :
    M.MemberSubset G.val A.val ∧ ¬ Dj_collected_d A.val a.val ∧
      ∀ x, M.MemberSubset x a.val → (M.mem x A.val ↔ Dj_core_d k ω x) := by
  have big : ¬ Core.CardinalLessOrEqual J P a := by
    intro small
    have lt := ZF.cardinalLess_powerSet Wr J pow
    exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual Wr J lt.1 small)
  refine ⟨?_,?_,?_⟩
  · intro x xg
    exact (level.cut.1 ⟨x,G.property.transitive_l Z xg⟩ xg).1
  · rintro ⟨D',da,hit⟩
    let B : Core.Domain := ⟨D',A.property.transitive_l Z da⟩
    refine level.no_bucket_l Wr big ⟨B,da,?_⟩
    intro x xa sub
    exact hit x.val xa (fun i ix => sub ⟨i,x.property.transitive_l Z ix⟩ ix)
  · intro x sub
    refine ⟨fun hx => A.property.transitive_l Z hx,fun cx => ?_⟩
    let y : Core.Domain := ⟨x,cx⟩
    exact ((level.subsets y).mp ((pow y).mpr (fun i hi => sub i.val hi))).2


end YesMetaZFC.SetTheory.InnerModel
