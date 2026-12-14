import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPass
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativeGraph

/-! # 低壳有效名字的高层像见证：先选标记，后取任意 Σ₁ 低壳。 -/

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

include oa ly r


theoremₛ Dj_names_d.window_access_l
    {n} {P₀ : (Fin (n+1) → High) → Prop} (h : Dj_query_d J P₀) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j W},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) →
      ∀ v : Fin n → High, (∀ i, M.mem (v i).val W) →
      (∃ y, P₀ (Fin.cases y v)) →
      ∃ y : High, M.mem y.val W ∧ P₀ (Fin.cases y v) := by
  obtain ⟨T,qt,read⟩ := r.read h true
  have good := (r.legal.rename_l (m := n+1) (fun _ => 0)).conj_l qt
  obtain_dep ⟨p,py,mark⟩ := dj_window_pass_l Z oa ly lo good
  refine ⟨p,py,?_⟩
  intro c' X' U' R' j' W' sx f tx pr image v hit ex
  obtain ⟨a,ax⟩ := Classical.axiomOfChoice fun i => (image _).mp (hit i)
  let b : Fin n → Low := fun i => ⟨a i,r.sub _ (r.fn.bound_l (ax i).2).1⟩
  have law (x : Low) (y : High) (e : Rd_entry_d x.val y.val G) :
      T (Fin.cases x b) ↔ P₀ (Fin.cases y v) :=
    read _ _ (Fin.cases ⟨(r.fn.bound_l e).1,e⟩
      (fun i => ⟨(r.fn.bound_l (ax i).2).1,(ax i).2⟩))
  obtain ⟨w,ws⟩ := ex
  obtain_dep ⟨i,id,iw⟩ := r.onto _ w.property
  obtain ⟨x,xr,xd,out⟩ := mark sx f tx pr b (fun i => (ax i).1)
    ⟨⟨i,r.sub _ id⟩,id,(law ⟨i,r.sub _ id⟩ w iw).mpr ws⟩
  obtain_dep ⟨z,zh,xz⟩ := r.fn.2.1 x.val xd
  exact ⟨⟨z,zh⟩,(image _).mpr ⟨x.val,xr,xz⟩,(law x ⟨z,zh⟩ xz).mp out⟩

end YesMetaZFC.SetTheory.InnerModel
