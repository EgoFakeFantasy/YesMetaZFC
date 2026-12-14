import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaSlice

/-! # 低域上的程序切片回收

先沿原低层内已给的单射把真值集合压成 κ 的子集，然后在同一层上
用有界分离拉回。这里的参数可取自完整前驱 X。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ η a R X Y L c E : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section Gap
variable (hw : M.IsOmega ω) (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
  (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
  (gap : Ra_first_gap_d R η L a X Y) (src : Spred_d I c X R E)
  (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw src ke wk le rel gap no

theoremₛ Ra_first_gap_d.indexed_query_l (ll : Ja_value_d R η L)
    {t f} (tl : M.mem t L) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f t κ)
    {P : B → Prop} (pred : Dj_query_d N (n := 1) (fun x => P (x 0))) :
    ∃ D, M.mem D L ∧ M.MemberSubset D t ∧
      ∀ x : B, M.mem x.val D ↔ M.mem x.val t ∧ P x := by
  have inc := ja_value_mono_l K gap.above ll gap.level
  have tr := ja_value_trans_l K gap.level
  let q := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have d : q.IsDelta0 := rd_entry0_delta_l ..
  have c : q.FreeClosed := by simp -implicitDefEqProofs [q]
  let σ : Fin 3 → Fin 2 ⊕ B := Fin.cases (.inl 0) (Fin.cases (.inl 1)
    (fun _ => .inr ⟨f,inc _ fl⟩))
  have test : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val f) :=
    ((dj_sigma_pure_l Z gap.level src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  have pre : Dj_query_d N (n := 2) (fun x => P (x 0)) := pred.rename_l (fun _ => 0)
  have via : Dj_query_d N (n := 1) (fun x => ∃ y : B, Rd_entry_d y.val (x 0).val f ∧ P y) :=
    (test.conj_l pre).exists_l
  obtain_dep ⟨C,cl,ck,read⟩ := gap.read_query_l Z hw src ke wk le rel no
    (P := fun i => ∃ y : B, Rd_entry_d y.val i.val f ∧ P y) via
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => f),fun _ => f⟩
  have law x : φ.denote ρ x ↔ ∃ i, M.mem i C ∧ Rd_entry_d x i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dl,cut⟩ := ja_separation_l Z le.1 ll tl φ ρ (Fin.cases cl (fun _ => fl))
  have sub : M.MemberSubset κ X := tr _ (inc _ (ja_value_ordinals_l K le.1 ll _ ke))
  refine ⟨D,dl,fun x dx => ((cut x).mp dx).1,fun x =>
    (cut x.val).trans ((and_congr Iff.rfl (law x.val)).trans ?_)⟩
  constructor
  · rintro ⟨xt,i,ic,xi⟩
    obtain ⟨y,yi,py⟩ := (read ⟨i,sub _ (ck i ic)⟩ (ck i ic)).mp ic
    have eq : y = x := Subtype.ext (inj.2 _ _ _ yi xi)
    exact ⟨xt,eq ▸ py⟩
  · rintro ⟨xt,px⟩
    obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x.val xt
    exact ⟨xt,i,(read ⟨i,sub _ ik⟩ ik).mpr ⟨x,xi,px⟩,xi⟩

theoremₛ Ra_first_gap_d.indexed_slice_l (ll : Ja_value_d R η L)
    {t f} (tl : M.mem t L) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f t κ)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (ρ : Env N n) :
    ∃ D, M.mem D L ∧ M.MemberSubset D t ∧ ∀ x : B, M.mem x.val D ↔
      M.mem x.val t ∧ Formula.satisfies (ρ.push x) φ := by
  let σ : Fin (n+1) → Fin 1 ⊕ B := Fin.cases (.inl 0) (fun i => .inr (ρ.bound i))
  refine gap.indexed_query_l Z hw ke wk le rel src no ll tl fl inj
    (P := fun x => Formula.satisfies (ρ.push x) φ) ?_
  exact ⟨n+1,φ,σ,hp,cp,fun _ => Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl)))⟩

end Gap
end YesMetaZFC.SetTheory.InnerModel
