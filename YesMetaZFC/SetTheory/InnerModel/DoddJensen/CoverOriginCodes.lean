import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverOriginReflect

/-! # 真鼠任意初始迭代段的逐点名字

所有低名在实际映射下逐点固定，并在整个目标域上仍唯一，不只是在值域内唯一。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Dj_gen1_d.origin_codes_l {σ x y}
    (hw : M.IsOmega ω) (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (tx : Dj_stage_d κ X U) (ty : Dj_stage_d δ Y V)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (pq : Rd_entry_d p q j) (gen : Dj_gen1_d k ω κ X U s p)
    (lim : M.IsLimitOrdinal σ) (cap : M.MemberSubset s σ)
    (fix : ∀ i, M.mem i σ → Rd_entry_d i i j)
    (xy : Rd_entry_d x y j) :
    ∃ t, Finite_d I ω t ∧ M.MemberSubset t σ ∧ M.mem t X ∧ M.mem t Y ∧
      ∀ ξ : Env (smdl_structure_l I (R := S) sy.1.2.1) 3,
        (ξ.bound 1).val = t → (ξ.bound 2).val = q →
        (Formula.satisfies ξ pr_sp_name_m ↔ (ξ.bound 0).val = y) := by
  obtain_dep ⟨a,oa,lx⟩ := tx.level
  obtain_dep ⟨b,ob,ly⟩ := ty.level
  obtain_dep ⟨r,B,or',_,lb,ht⟩ := ja_height_exists_l Z (A := U) hw lim
  have sub : M.MemberSubset B X := by
    refine ja_value_mono_l K ?_ lb lx
    exact ja_index_le_of_ordinals_l Z hw or' oa lb lx
      (fun i ib oi => f.inject.1.input_mem_of_pairMember (fix i ((ht i).mpr ⟨ib,oi⟩)))
  obtain_dep ⟨t,tb,fin,st,read⟩ := gen.2.2.2.origin_names_l Z hw oa lx or' lb ht lim sub
    sx cap gen.parameter_mem_l x (f.inject.1.input_mem_of_pairMember xy)
  have tt := f.origin_fixed_l Z sx sy hw (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    (ja_value_closed_l K oa lx).1 fin (fun i h => fix i (st i h))
  have yt := f.inject.1.output_mem_of_pairMember tt
  refine ⟨t,fin,st,sub _ tb,yt,?_⟩
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let D₂ := smdl_structure_l I (R := S) sy.1.2.1
  let ρ : Env N 2 := ⟨Fin.cases ⟨t,sub _ tb⟩ (fun _ => ⟨p,gen.parameter_mem_l⟩),
    fun _ => ⟨p,gen.parameter_mem_l⟩⟩
  let ζ : Env D₂ 2 := ⟨Fin.cases ⟨t,yt⟩ (fun _ => ⟨q,f.inject.1.output_mem_of_pairMember pq⟩),
    fun _ => ⟨q,f.inject.1.output_mem_of_pairMember pq⟩⟩
  intro ξ a' b'
  have law := f.origin_unique_l Z sx sy (ja_value_trans_l K ly)
    pr_sp_name_sigma1_l pr_sp_name_closed_l ρ ζ (Fin.cases tt (fun _ => pq)) xy
    (fun v => read (ρ.push v) rfl rfl) (ξ.bound 0)
  refine (Formula.closed_env_l _ pr_sp_name_closed_l ?_).trans law
  exact funext (Fin.cases rfl (Fin.cases (Subtype.ext a') (Fin.cases (Subtype.ext b') (fun i => i.elim0))))


end YesMetaZFC.SetTheory.InnerModel
