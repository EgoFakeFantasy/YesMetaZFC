import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaValues

/-! # 新代表的二元比较矩阵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G η L Y f g : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L α X Y)
  (src : Spred_d I c X R E) (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
  (ll : Ja_value_d R η L) (lim : M.IsLimitOrdinal κ)
  (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw ke wk le rel gap src no ll lim pool

/-- 种子可变，故一定在完整的 κ² 上判定，不能用同一行上的比较代替。 -/
theoremₛ Dj_sigma_pool_d.compare_l (fg : M.mem f G) (gg : M.mem g G)
    (P : M.Domain → M.Domain → Prop)
    (p : Dj_query_d N (n := 2) (fun x => P (x 0).val (x 1).val)) :
    Dj_matrix_in_d κ L (Dj_apply_d f g P) := by
  have sub : M.MemberSubset κ X := (ja_value_trans_l K gap.level) κ
    (ja_value_ordinals_l K gap.ordinal gap.level κ (gap.above _ ke))
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  let a : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  let W := fun (_ : Fin 2 → B) (y : Fin 2 → B) => P (y 0).val (y 1).val
  obtain ⟨Q,q,read⟩ := pool.values_l Z hw gap.ordinal gap.level src h
    (Fin.cases fg (fun _ => gg)) a (P := W) (p.rename_l (Fin.natAdd 2))
  obtain ⟨d,φ,ρ,hp,cp,run⟩ := q.binary_l
  obtain_dep ⟨D,dl,_,test⟩ := gap.sigma_matrix_l Z hw ke wk le rel src no ll lim hp cp ρ
  refine ⟨D,dl,fun i ik l lk => ?_⟩
  let u : B := ⟨i,sub i ik⟩
  let v : B := ⟨l,sub l lk⟩
  let t : Fin 2 → B := Fin.cases v (fun _ => u)
  refine (test u v ik lk).trans ((run u v).trans
    ((read t (Fin.cases ik (fun _ => lk))).trans ?_))
  constructor
  · rintro ⟨y,r,ok⟩
    exact ⟨(y 0).val,(y 1).val,r 0,r 1,ok⟩
  · rintro ⟨x,y,ix,ly,ok⟩
    let b : Fin 2 → B := Fin.cases ⟨x,(((pool f).mp fg).1.bound_l ix).2⟩
      (fun _ => ⟨y,(((pool g).mp gg).1.bound_l ly).2⟩)
    exact ⟨b,Fin.cases ix (fun _ => ly),ok⟩

theoremₛ Dj_sigma_pool_d.extender_l {δ j T}
    (s : Dj_frame_d k κ L δ T j) (kd : M.mem κ δ) :
    Dj_ext_d k κ L δ δ T j X G := by
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  obtain_dep ⟨u,v,ul,vl,fu,fv,hit⟩ := ja_coordinates_l Z hw le.1 ll lim kl
  have joint : Dj_directed_d κ δ j := fun _ _ => s.combine_l Z ul vl fu fv hit
  refine ⟨s,fun _ h => h,⟨κ,kd⟩,joint,fun f fg => ((pool f).mp fg).1,
    fun f g fg gg => pool.compare_l Z hw ke wk le rel gap src no ll lim fg gg Eq ?_,
    fun f g fg gg => pool.compare_l Z hw ke wk le rel gap src no ll lim fg gg M.mem ?_⟩
  · let p : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
    have d : p.IsDelta0 := .atom ..
    have c : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
    exact (dj_sigma_pure_l Z gap.level src d c).iff_l fun _ =>
      Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  · let p : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have d : p.IsDelta0 := .mem ..
    have c : p.FreeClosed := ⟨rfl,rfl⟩
    exact (dj_sigma_pure_l Z gap.level src d c).iff_l fun _ => Formula.satisfies_mem_iff ..

end YesMetaZFC.SetTheory.InnerModel
