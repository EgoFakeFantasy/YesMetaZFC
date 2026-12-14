import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNamedChoice

/-! # 同一高层图的低码及 Π₂ 取证

把保留用原基谓词或附加谓词所作的查询分开。
一个共用的取证事实随后给出两种语言的传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {C d Q R : M.Domain}

/-- 这里只是外部语义引理的缩写，程序、函数图和种子全是旧对象。 -/
def Dj_table_uniform_d (k : M.Models KP) (src : Spred_d (kp_pair_l k) d C Q R)
    (κ U : M.Domain) : Prop :=
  let H := smdl_structure_l (kp_pair_l k) (R := R) src.1.2.1
  ∀ {n} (h : Fin n → M.Domain), (∀ r, M.mem (h r) U) →
    ∀ {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
    (∀ i, M.mem i κ → ∃ ρ : Env H n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ ∃ t, Formula.satisfies (ρ.push t) φ) →
    ∃ g, M.mem g U ∧ ∀ i, M.mem i κ → ∃ ρ : Env H (n+1),
      (∀ r, Rd_entry_d i (ρ.bound r).val (Fin.cases g h r)) ∧ Formula.satisfies ρ φ

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {ω κ A α X c P S C d Q R D F G U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  {low : Spred_d I c X P S} {high : Spred_d I d C Q R} (am : Ra_closed_d P X)
  (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) (kx : M.mem κ X)
  (ax : M.mem A X) (cc : Dj_core_d k ω C)
  (f : Dj_names_d k ω low high D F) (pool : Dj_sigma_pool_d k ω κ c X G)
  (stock : Dj_named_pool_d k ω κ D F C G U)
local_alias "N" => smdl_structure_l I (R := S) low.1.2.1
local_alias "H" => smdl_structure_l I (R := R) high.1.2.1
local_alias "B" => {v // M.mem v X}
local_alias "W" => {v // M.mem v C}

include hw oa lx am cx cp kx ax cc f pool stock

theoremₛ Dj_named_pool_d.uniform_l {d' A' R'} (src : Spred_d I d' C A' R')
    (lift : ∀ {n} {φ : Formula 1 n}, Pr_sigma1_d φ → φ.FreeClosed →
      Dj_query_d H (n := n) (fun y => Formula.satisfies
        (⟨y,fun _ => Classical.choice (smdl_structure_l I (R := R') src.1.2.1).nonempty⟩ :
          Env (smdl_structure_l I (R := R') src.1.2.1) n) φ)) :
    Dj_table_uniform_d k src κ U := by
  intro n h hu φ hp c₀ all
  let W' := smdl_structure_l I (R := R') src.1.2.1
  have fn {h} (hu : M.mem h U) := ((stock h).mp hu).1
  obtain_dep ⟨g,gu,sel⟩ := stock.select_l Z hw oa lx am cx cp kx ax cc f pool h hu
    (lift hp c₀) (by
      intro i ik y iy
      obtain ⟨ρ,ir,z,ok⟩ := all i ik
      refine ⟨z,(Formula.closed_env_l φ c₀ (ρ := ρ.push z) ?_).mp ok⟩
      exact funext (Fin.cases rfl (fun t => Subtype.ext
        ((fn0_function_l k (fn (hu t))).1.2 _ _ _ (ir t) (iy t)))))
  refine ⟨g,gu,fun i ik => ?_⟩
  let a : Fin (n+1) → M.Domain := Fin.cases g h
  have coords : ∀ r, Fn0_d κ C (a r) := Fin.cases (fn gu) (fun r => fn (hu r))
  obtain_dep ⟨e,ie⟩ := dj_point_coords_l coords ik
  let y : Fin (n+1) → W := fun r => ⟨e r,((coords r).bound_l (ie r)).2⟩
  exact ⟨⟨y,fun _ => Classical.choice W'.nonempty⟩,ie,sel i ik y ie⟩

theoremₛ Dj_named_pool_d.predicate_l : Dj_table_uniform_d k high κ U := by
  refine stock.uniform_l Z hw oa lx am cx cp kx ax cc f pool high ?_
  intro n φ hp c₀
  exact ⟨n,φ,Sum.inl,hp,c₀,fun _ => Iff.rfl⟩

theoremₛ Dj_named_pool_d.base_l {d' A' R' β} (ly : Ja_value_d A' β C)
    (ac : M.mem A' C) (src : Spred_d I d' C A' R') :
    Dj_table_uniform_d k src κ U := by
  refine stock.uniform_l Z hw oa lx am cx cp kx ax cc f pool src ?_
  intro n φ hp c₀
  exact (dj_amen_translate_l Z ly src high ac hp c₀).iff_l fun _ => Formula.closed_env_l _ c₀ rfl

variable {L : M.Domain}
variable {δ j Y T V m : M.Domain}
  (real : Dj_real_d k κ L δ δ Y j C U T V)
  (main : Dj_principal_d κ δ C U T V m) (choice : Dj_choice_d κ L U)

include real main choice

/-- 固定同一个 κ→δ，所有原有界关系码同像，不假定更大的域也有相同图。 -/
theoremₛ Dj_real_d.named_code_l {A' β} (ob : M.IsOrdinal β) (ly : Ja_value_d A' β C)
    (kc : M.mem κ C) (idx : Dj_name_index_d k low κ D F)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) :
    Dj_frame_d k κ C δ T m ∧
      (∀ u v, M.mem u C → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      ∃ g, M.mem g U ∧ ∀ ξ, M.mem ξ δ → Dj_realize_d V g ξ ξ := by
  obtain_dep ⟨g,gu,same⟩ := stock.identity_l Z hw oa lx am cx cp kx ax cc f pool
    ((ja_value_trans_l K ly) _ kc) idx
  have id i x (ix : Rd_entry_d i x g) : i = x :=
    (fn0_function_l k (real.functions _ gu)).1.2 i i x
      (same _ ((real.functions _ gu).bound_l ix).1) ix
  obtain ⟨move,coords⟩ := real.id_value_l Z main gu id choice kc ok od
  have frame : Dj_frame_d k κ C δ T m :=
    ⟨move,real.principal_inj_l Z main,(ja_value_closed_l K ob ly).1,
      fun d c => real.principal_delta_l Z main choice d c,fun _ h => ja_separation_l Z ob ly h,
      fun φ ρ => ja_uniform_l Z ob ly kc kc φ ρ⟩
  refine ⟨frame,?_,g,gu,coords⟩
  intro u v ux b uv
  rcases b with h | h
  · exact real.id_subset_l Z main choice gu id coords frame ux h uv
  exact real.id_relation_l Z main choice gu id coords frame ux h uv

end YesMetaZFC.SetTheory.InnerModel
