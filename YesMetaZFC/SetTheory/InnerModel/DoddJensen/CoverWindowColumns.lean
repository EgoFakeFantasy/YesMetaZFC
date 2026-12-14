import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRud
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenRecord

/-! # 一张固定五槽表给出任意内部有限参数的见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P G l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
  {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "Low" => {z // M.mem z Y}
local_alias "High" => {z // M.mem z H}




theoremₛ dj_window_numbers_l (hw : M.IsOmega ω) (cl : Rd_closed_d W)
    (uw : M.mem u W) : M.MemberSubset ω W := by
  apply hw.induction (fun x => M.mem x W)
  · obtainₛ D, read := ⟪x ∈ ω | x ∈ W⟫
    exact ⟨D,read⟩
  · intro e empty
    obtain_dep ⟨b,bw,sub⟩ := cl.exists_l k .diff uw uw uw
    have eq := Z.1.eq_of_same_members b e (fun x =>
      iff_of_false (fun hx => ((sub x).mp hx).2 ((sub x).mp hx).1) (empty x))
    exact eq ▸ bw
  · intro i _ iw j add
    exact rd_succ_closed_l k cl iw add

include oa ly r in
theoremₛ Dj_names_d.window_columns_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d B β H)
    (amen : Ra_closed_d P H) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j W},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) →
      M.MemberSubset W H → Rd_closed_d W → ∀ u, M.mem u W →
      ∀ {n} {φ : Formula 1 (n+1)}, Pr_sigma1_d φ → φ.FreeClosed →
      ∀ ρ : Env J n, (∀ i, M.mem (ρ.bound i).val W) →
      (∃ x : High, Formula.satisfies (ρ.push x) φ) →
      ∃ x : High, M.mem x.val W ∧ Formula.satisfies (ρ.push x) φ := by
  let ξ (w : Fin 5 → High) : Env J 5 := ⟨w,fun _ => Classical.choice J.nonempty⟩
  have q : Dj_query_d J (n := 5) (fun w => Formula.satisfies (ξ w) pr_swt_m) :=
    ⟨5,pr_swt_m,Sum.inl,pr_swt_sigma1_l,pr_swt_closed_l,fun _ => Iff.rfl⟩
  obtain_dep ⟨p,py,mark⟩ := r.window_access_l Z oa ly q
  refine ⟨p,py,?_⟩
  intro c' X' U' R' j' W' sx f tx pr image sub cl u uw n φ hp cp ρ inside ex
  have nt := dj_window_numbers_l Z hw cl uw
  obtain_dep ⟨a,m,F,t,i,b,s,ha,iw,bw,fs,test⟩ :=
    pr_s1_query_l Z hw hi (ja_value_trans_l K lh) sub uw hp cp ρ inside
  have aw := rd_sformula_mem_l Z hw cl nt ha.1
  have sw := rd_finite_seq_mem_l Z hw cl uw bw fs
  let v : Fin 4 → High := Fin.cases ⟨u,sub _ uw⟩ (Fin.cases ⟨a,sub _ aw⟩
    (Fin.cases ⟨i,sub _ (nt i iw)⟩ (fun _ => ⟨s,sub _ sw⟩)))
  have hit : ∀ h, M.mem (v h).val W' :=
    Fin.cases uw (Fin.cases aw (Fin.cases (nt i iw) (fun _ => sw)))
  have law (x : High) : Formula.satisfies (ξ (Fin.cases (motive := fun _ => High) x v)) pr_swt_m ↔
      Formula.satisfies (ρ.push x) φ :=
    (dj_amen_read_l Z (n := m) (F := F) (r := t) hw ob lh hi amen (ξ (Fin.cases (motive := fun _ => High) x v)) ha iw).trans (test x)
  obtain ⟨x,xw,yes⟩ := mark sx f tx pr image v hit (ex.imp fun y hy => (law y).mpr hy)
  exact ⟨x,xw,(law x).mp yes⟩

end YesMetaZFC.SetTheory.InnerModel
