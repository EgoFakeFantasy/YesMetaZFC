import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorTarget

/-! # 共同 Σ₁ 读式在每个低层种子上的颜色

用同一组参数的常值代表与一条给定低层代表共用坐标。
所有环境只服务于满足性定理；低层颜色是模型内的真实集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A A' η L δ Y j β B b Q E γ C c P R G T F U V H m S e W D J :
  M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {low : Spred_d I b B Q E} {high : Spred_d I c C P R}
  {dst : Spred_d I e V S W}
local_alias "N" => smdl_structure_l I (R := R) high.1.2.1
local_alias "M₀" => smdl_structure_l I (R := E) low.1.2.1
local_alias "N₁" => smdl_structure_l I (R := W) dst.1.2.1


def Dj_color_read_d (k : M.Models KP) {c C P R e V S W : M.Domain}
    (high : Spred_d (kp_pair_l k) c C P R) (dst : Spred_d (kp_pair_l k) e V S W)
    (m Q T Q' : M.Domain) : Prop :=
  let A₀ := smdl_structure_l (kp_pair_l k) (R := R) high.1.2.1
  let A₁ := smdl_structure_l (kp_pair_l k) (R := W) dst.1.2.1
  ∃ n, ∃ φ : Formula 1 (n+1), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∃ (ξ : Env A₀ n) (ζ : Env A₁ n),
      (∀ i, Rd_entry_d (ξ.bound i).val (ζ.bound i).val m) ∧
      (∀ x : A₀.Domain, M.mem x.val Q ↔ Formula.satisfies (ξ.push x) φ) ∧
      ∀ y : A₁.Domain, M.mem y.val Q' ↔ M.mem y.val T ∧ Formula.satisfies (ζ.push y) φ

variable (lo : Dj_real_d k κ L δ δ Y j B G T F)
  (tab : Dj_color_table_d k ω κ A L δ Y j high U V H m)
  (inc : M.MemberSubset G U)
  (clip : ∀ h, M.mem h U → ∃ g, M.mem g G ∧
    ∀ i y, Rd_entry_d i y h → M.mem y B → Rd_entry_d i y g)
  (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
  (sub : M.MemberSubset L C) (sk : M.MemberSubset κ C)
  (color : Dj_table_color_d δ j U H P S)
include lo tab inc clip tb tc sub sk color

theoremₛ Dj_color_read_d.realize_l {Q'} (read : Dj_color_read_d k high dst m Q T Q') :
    Dj_table_color_d δ j G F Q Q' := by
  obtain ⟨n,φ,hp,cp,ρ,σ,par,src,dest⟩ := read
  have hi := tab.real
  obtain_dep ⟨g,gu,id⟩ := tab.id
  have ex i : ∃ f, M.mem f U ∧ Rs_const_d κ (ρ.bound i).val f :=
    ((tab.main.2 _ _).mp (par i)).2.imp fun _ h => ⟨h.1,h.2.1⟩
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice ex
  intro h hg ξ xd y hy
  have hv := lo.clip_agree_l Z hi inc clip tb hg xd hy
  have yt := lo.bound_l Z (x := ⟨h,ξ,hg,xd⟩) hy
  let z : N₁.Domain := ⟨y,hi.bound_l Z (x := ⟨h,ξ,inc _ hg,xd⟩) hv⟩
  have yes := hi.colored_sigma_l Z (src := high) (dst := dst) tab.pick tab.trc sub sk gu id
    tab.main tc tab.choice color hp cp ξ xd (Fin.cases h f) (Fin.cases (inc _ hg) (fun i => (hf i).1))
    (σ.push z) (Fin.cases hv (fun i => hi.const_at_l Z tab.main xd (hf i).1 (hf i).2 (par i)))
  refine (hi.inter_l Z (hi.principal_l Z xd) yes).mono_l
    (Q := fun i => ∀ x, Rd_entry_d i x h → (M.mem x Q ↔ M.mem y Q')) ?_
  intro i hit x ix
  let w : N.Domain := ⟨x,((hi.functions _ (inc _ hg)).bound_l ix).2⟩
  exact (src w).trans ((hit.2 (ρ.push w) (Fin.cases ix (fun r => (hf r).2 i hit.1))).trans
    ((dest z).trans (and_iff_right yt)).symm)

end YesMetaZFC.SetTheory.InnerModel
