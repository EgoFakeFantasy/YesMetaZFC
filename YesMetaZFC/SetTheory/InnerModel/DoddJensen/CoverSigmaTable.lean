import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaNames

/-! # 原层上统一的二元命名关系

不要求有效名已预先被筛选为集合。对任何参数的同一 Σ₁ 查询给出完整
二元真值表；仅在 K 里作分离，不把整张表当成原相对层的成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω H S d V : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_core_d.sigma_table_l (hw : M.IsOmega ω) (cs : Dj_core_d k ω S)
    (level : Ra_level_d S H) (dst : Spred_d I d H S V)
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := V) dst.1.2.1) n) :
    ∃ P, Dj_core_d k ω P ∧ M.IsSetRelationOn I P H ∧
      ∀ x y : (smdl_structure_l I (R := V) dst.1.2.1).Domain,
        Rd_entry_d x.val y.val P ↔ Formula.satisfies ((ρ.push x).push y) φ := by
  obtain_dep ⟨a,oa,lh⟩ := level
  have ch := cs.jensen_l Z hw oa lh
  obtain_dep ⟨B,sq⟩ := KP.kprod_exists_l k H H
  obtain ⟨ψ,ds,cc,read⟩ := dj_sigma_pairs_l Z hp cp
  obtain_dep ⟨P,core,sub,cut⟩ :=
    cs.sigma_cut_l Z hw ⟨a,oa,lh⟩ dst (ch.product_l Z hw ch sq) ds cc ρ
  obtain ⟨rel,ok⟩ := read dst (ja_value_trans_l K lh) (ja_value_closed_l K oa lh).1 ρ sq sub cut
  exact ⟨P,core,rel,fun x y => ok x y x.property y.property⟩

/-- 把有效名字与所有原层值配成同一张 K 关系；每值至少有一个名字，
不预设所有内部序数码都能求值或均为单值。 -/
theoremₛ Ra_pr1_d.name_table_l {a η E κ} (hw : M.IsOmega ω) (cs : Dj_core_d k ω S)
    (oa : M.IsOrdinal a) (lh : Ja_value_d S a H) (src : Spred_d I d H S V)
    (ex : M.mem η H) (ll : Ja_value_d S η E) (ke : M.mem κ η)
    (rel : M.IsSetRelationOn I S κ) (proj : Ra_pr1_d k ω d H η) :
    ∃ p P, M.mem p H ∧ Ra_generated_d k ω S H η p ∧
      Dj_core_d k ω P ∧ M.IsSetRelationOn I P H ∧
      (∀ ζ : Env (smdl_structure_l I (R := V) src.1.2.1) 3,
        (ζ.bound 2).val = p → (Rd_entry_d (ζ.bound 1).val (ζ.bound 0).val P ↔
          Formula.satisfies ζ pr_sp_name_m)) ∧
      ∀ x, M.mem x H → ∃ r, M.mem r E ∧ Finite_d I ω r ∧ M.MemberSubset r η ∧
        ∀ y, Rd_entry_d r y P ↔ y = x := by
  obtain_dep ⟨p,ph,gen,names⟩ := proj.floor_names_l Z hw oa lh src ex ll ke rel
  let N := smdl_structure_l I (R := V) src.1.2.1
  let u : N.Domain := ⟨p,ph⟩
  let ρ : Env N 1 := ⟨fun _ => u,fun _ => u⟩
  obtain_dep ⟨P,cp,rp,read⟩ :=
    cs.sigma_table_l Z hw ⟨a,oa,lh⟩ src (n := 1) pr_sp_name_sigma1_l pr_sp_name_closed_l ρ
  refine ⟨p,P,ph,gen,cp,rp,?_,?_⟩
  · intro ζ eq
    refine (read (ζ.bound 1) (ζ.bound 0)).trans (Formula.closed_env_l _ pr_sp_name_closed_l ?_)
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases (Subtype.ext eq.symm) (fun i => i.elim0))))
  intro x xh
  obtain_dep ⟨r,re,fin,low,test⟩ := names x xh
  have rh := rd_finite_mem_l Z hw (ja_value_closed_l K oa lh).1 ph fin
    (fun i ir => ja_value_trans_l K lh η ex i (low i ir))
  let t : N.Domain := ⟨r,rh⟩
  have law y (yh : M.mem y H) : Rd_entry_d r y P ↔ y = x :=
    (read t ⟨y,yh⟩).trans (test _ rfl rfl)
  refine ⟨r,re,fin,low,fun y =>
    ⟨fun ry => (law y (rp.2 r y ry).2).mp ry,fun eq => ?_⟩⟩
  exact (law y (eq.symm ▸ xh)).mpr eq

end YesMetaZFC.SetTheory.InnerModel
