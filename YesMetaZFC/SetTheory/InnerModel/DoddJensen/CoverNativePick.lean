import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeGraph

/-! # 低层逐行的双元部分查询

传入的参数在同一实际主图上取常值代表。只在存在见证的行承诺选取；
没有为其余各行额外预设一张完备表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc sub sk ug uid main

theoremₛ Dj_real_d.binary_pick_l {H : N.Domain → N.Domain → Prop}
    (q : Dj_query_d N (n := 2) (fun x => H (x 1) (x 0))) {h} (hg : M.mem h G) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∀ x : N.Domain, Rd_entry_d i x.val h →
      (∃ y, H x y) → ∃ y : N.Domain, Rd_entry_d i y.val g ∧ H x y := by
  obtain ⟨n,φ,ρ,d,c₀,run⟩ := q.binary_l
  have cs (r : Fin n) : ∃ f, M.mem f G ∧ Rs_const_d κ (ρ.bound r).val f := by
    obtain_dep ⟨v,_,jv⟩ := (real.principal_inj_l Z main).1.2.2 _ (ρ.bound r).property
    obtain_dep ⟨f,fg,con,_⟩ := ((main.2 _ _).mp jv).2
    exact ⟨f,fg,con⟩
  obtain_dep ⟨f,ok⟩ := Classical.axiomOfChoice cs
  obtain_dep ⟨g,gg,sel⟩ := real.partial_pick_l Z (src := src) pick trc sub sk ug uid main
    d c₀ (Fin.cases h f) (Fin.cases hg (fun r => (ok r).1))
  refine ⟨g,gg,fun i ik x ix he => ?_⟩
  obtain ⟨y,hy⟩ := he
  obtain ⟨z,iz,sat⟩ := sel i ik (ρ.push x) (Fin.cases ix (fun r => (ok r).2 i ik))
    ((Formula.satisfies_exists_iff ..).mpr ⟨y,(run x y).mpr hy⟩)
  exact ⟨z,iz,(run x z).mp sat⟩

end YesMetaZFC.SetTheory.InnerModel
