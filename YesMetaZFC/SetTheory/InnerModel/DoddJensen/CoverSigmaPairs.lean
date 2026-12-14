import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaCoreCut

/-! # 同一带谓词的二元式在不同层上用有序对作索引 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dj_sigma_pairs_l {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ ψ : Formula 1 (n+1), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {d T S V : M.Domain} (dst : Spred_d I d T S V), M.TransitiveSet T → Rd_closed_d T →
        ∀ (η : Env (smdl_structure_l I (R := V) dst.1.2.1) n) {A Q W},
          M.IsCartesianProduct I Q A A → M.MemberSubset W Q →
          (∀ z : {v // M.mem v T}, M.mem z.val W ↔ M.mem z.val Q ∧ Formula.satisfies (η.push z) ψ) →
          M.IsSetRelationOn I W A ∧
          ∀ x y : {v // M.mem v T}, M.mem x.val A → M.mem y.val A →
            (Rd_entry_d x.val y.val W ↔ Formula.satisfies ((η.push x).push y) φ) := by
  let tag := kpair0_m (.bound 2 : Term (n+3)) (.bound 1) .newest
  have d : tag.IsDelta0 := kpair0_delta_l ..
  have c : tag.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  let f : Fin (n+2) → Fin (n+3) := Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))
  let g := fun i => Term.bound (f i)
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure d) (pr_base_closed_l tag c) (hp.bind_l g)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) φ).mpr cp)
  refine ⟨.existsE (.existsE ψ),.existsE (.existsE hψ),cψ,?_⟩
  intro d' T S V dst tr cl η A Q W sq sub rows
  let N := smdl_structure_l I (R := V) dst.1.2.1
  have turn (z x y : N.Domain) : Formula.satisfies (((η.push z).push x).push y) ψ ↔
      KPair_d M z.val x.val y.val ∧ Formula.satisfies ((η.push x).push y) φ := by
    rw [read,pr_base_sat_l I k dst tr _ _ d]
    refine and_congr (kpair0_sat_l Z.1 ..) ((Formula.satisfies_rename _ f φ).trans ?_)
    exact Formula.closed_env_l φ cp (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z zw
    obtain_dep ⟨x,_,y,_,xy⟩ := (sq z).mp (sub _ zw)
    exact ⟨x,y,xy⟩
  · rintro x y ⟨z,xy,zw⟩
    obtain_dep ⟨x',xa,y',ya,xy'⟩ := (sq z).mp (sub _ zw)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy xy'
    exact ⟨xa,ya⟩
  · intro x y xa ya
    obtain_dep ⟨z,xy⟩ := I.total x.val y.val
    let w : N.Domain := ⟨z,cl .opair _ _ _ x.property y.property x.property _ (rd_opair_value_l Z.1 xy)⟩
    have eq := rows w
    simp only [Formula.satisfies_exists_iff] at eq
    constructor
    · rintro ⟨v,tag',vw⟩
      have vz := kpair_unique_l M Z.1 tag' xy
      obtain_dep ⟨_,x',y',yes⟩ := eq.mp (show M.mem z W from vz ▸ vw)
      obtain ⟨p,ok⟩ := (turn w x' y').mp yes
      have h := kpair_injective_l M p xy
      exact (Subtype.ext h.1 : x' = x) ▸ (Subtype.ext h.2 : y' = y) ▸ ok
    · intro ok
      exact ⟨z,xy,eq.mpr ⟨(sq z).mpr ⟨x.val,xa,y.val,ya,xy⟩,x,y,(turn w x y).mpr ⟨xy,ok⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
