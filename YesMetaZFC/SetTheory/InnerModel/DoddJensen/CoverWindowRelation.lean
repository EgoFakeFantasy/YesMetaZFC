import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveWindowImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorDescent

/-! # 用整个反射壳与共尾的低部图确定长幂中的大基谓词

关系可在 η² 上；不要求它是 η 层的元素。只把它在每个低部元素
上的截面送进两张图。高度相同保证比较时没有落到 τ 以外的端点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

private set_predicate Dj_window_rel_d / dj_window_rel_m (i R) in M using Z.1 :=
  ⟪∀ p ∈ R, ∃ u ∈ i, ∃ v ∈ i, kpair0_sat_l(p,u,v)⟫

theoremₛ Dj_bounded_map_d.window_relation_l {r m} (hw : M.IsOmega ω)
    (s : Dj_bounded_map_d H T m) (h : Lr_map_d k ω B j Φ)
    (link : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y j)
    (same : ∀ x y, Rd_entry_d x y r → Rd_entry_d x y m)
    (fr : Fn0_d E F r) (co : Ra_cofinal_d F r)
    (cl : Ra_closed_d R E) (tf : M.TransitiveSet F) (cf : Rd_closed_d F)
    (all : M.MemberSubset τ F)
    (image : Rd_entry_d η τ j) (hit : Rd_entry_d η τ m)
    (rel : M.IsSetRelationOn I R η) (rs : Rd_entry_d R S j) (rh : M.mem R H) :
    Rd_entry_d R S m := by
  obtain_dep ⟨S',_,rs'⟩ := s.graph.2.1 R rh
  let φ := dj_window_rel_m (.newest : Term 2) (.bound 1)
  let ρ (i x : M.Domain) : Env M 2 := ⟨Fin.cases i (fun _ => x),fun _ => i⟩
  have sat i x : Formula.satisfies (ρ i x) φ ↔ Dj_window_rel_d i x := dj_window_rel_sat_l Z ..
  have bounded : Formula.satisfies (ρ η R) φ := by
    apply (sat η R).mpr
    intro p pr
    obtain_dep ⟨u,v,pair⟩ := rel.1 p pr
    obtain ⟨ue,ve⟩ := rel.2 u v ⟨p,pair,pr⟩
    exact ⟨u,ue,v,ve,pair⟩
  have delta : φ.IsDelta0 := .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have inside {U} (hu : Formula.satisfies (ρ τ U) φ) : M.MemberSubset U F := by
    intro z zu
    obtain_dep ⟨x,xt,y,yt,tag⟩ := (sat τ U).mp hu z zu
    obtain_dep ⟨A',af,pair⟩ := cf.exists_l k .pair (all x xt) (all y yt) (all x xt)
    obtain_dep ⟨Q,qf,sq⟩ := ja_prod_l k cf af af
    exact tf Q qf z ((sq z).mpr ⟨x,(pair x).mpr (.inl rfl),y,(pair y).mpr (.inr rfl),tag⟩)
  have left := inside ((h.delta_l Z hw φ closed delta (ρ η R) (ρ τ S)
    (Fin.cases image (fun _ => rs))).mp bounded)
  have right := inside ((s.delta delta closed (ρ η R) (ρ τ S')
    (Fin.cases hit (fun _ => rs'))).mp bounded)
  let ψ := ra_cut_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ν' (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have read a b c : Formula.satisfies (ν' a b c) ψ ↔ Ra_cut_d a b c := ra_cut_sat_l ..
  have cp : ψ.FreeClosed := ra_cut_m_freeClosed _ _ _ rfl rfl rfl
  have agree z (zf : M.mem z F) : M.mem z S ↔ M.mem z S' := by
    obtain_dep ⟨u,v,uv,zv⟩ := co z zf
    obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k R u
    obtain_dep ⟨Q,_,pq⟩ := fr.2.1 P (cl.2 u (fr.bound_l uv).1 P cut)
    have hg := (read R u P).mpr cut
    have l := (read S v Q).mp ((h.delta_l Z hw ψ cp (ra_cut_delta_l ..)
      (ν' R u P) (ν' S v Q) (Fin.cases rs (Fin.cases (link u v uv)
      (fun _ => link P Q pq)))).mp hg)
    have t' := (read S' v Q).mp ((s.delta (ra_cut_delta_l ..) cp
      (ν' R u P) (ν' S' v Q) (Fin.cases rs' (Fin.cases (same u v uv)
      (fun _ => same P Q pq)))).mp hg)
    exact ⟨fun a => (t'.1 z (l.2 z zv a)).2,fun a => (l.1 z (t'.2 z zv a)).2⟩
  have eq : S = S' := Z.1.eq_of_same_members S S' fun z =>
    ⟨fun x => (agree z (left z x)).mp x,fun x => (agree z (right z x)).mpr x⟩
  exact eq.symm ▸ rs'

end YesMetaZFC.SetTheory.InnerModel
