import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoir
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDiagram

/-! # 从首缺口下的实际代表池坍塌到全层有界嵌入

用内部关系的限制传递良基性，不把 H 内的函数库与所有 K 内的函数库混同。
坐标投影由 H 中的 κ² 码获得；反方向只需实际重标函数落入 H。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ H G X δ Y j : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

/-- 限制在 H 的实际函数和所有 δ 坐标上。关系、非空子集和极小元均在 M 中。 -/
theoremₛ Dj_long_wf_d.pool_raw_l (wf : Dj_long_wf_d k ω κ j δ)
    (ch : Dj_core_d k ω H) (p : Dj_pool_d H κ H G) :
    ∃ T F, Dj_ext_raw_d k κ δ j G T F := by
  have kh := p.1.1
  obtain_dep ⟨G',stock,_⟩ := dj_core_stock_l C hw (ch.transitive_l Z kh) ch
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, read := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using I
  obtainₛ Q, sq := ⟪G' ×ₖ δ⟫
  obtainₛ S, _high, test := ⟪x,y ∈ Q | Dj_ext_edge_d(κ,j,x,y)⟫ using I
  have bq : M.MemberSubset B Q := by
    intro z zb
    obtain_dep ⟨f,fg,x,xd,tag⟩ := (prod z).mp zb
    obtain ⟨fn,fh⟩ := (p.2 f).mp fg
    exact (sq z).mpr ⟨f,(stock.read f).mpr ⟨fn,ch.transitive_l Z fh⟩,x,xd,tag⟩
  have bound : Wf_rel_d B R := by
    intro T tb ne
    obtain_dep ⟨x,xt,least⟩ := wf ch (p.1.trans_l Z) kh stock.read sq test T
      (fun y yt => bq y (tb y yt)) ne
    exact ⟨x,xt,fun y yt yx => least y yt ((test y x).mpr
      ⟨bq y (tb y yt),bq x (tb x xt),((read y x).mp yx).2.2⟩)⟩
  obtain_dep ⟨T,F,col⟩ := wc_map_exists_l Z bound
  exact ⟨T,F,B,R,prod,read,col⟩

/-- 整个前驱层 H 的长超幂及常值图。low 可取首缺口的 old；不需 H ∈ H
或 X 包含整个 K 的 κ² 关系。 -/
theoremₛ Dj_frame_d.reservoir_l (s : Dj_frame_d k κ X δ Y j)
    (wf : Dj_long_wf_d k ω κ j δ) (ch : Dj_core_d k ω H)
    (kd : M.mem κ δ) (lk : M.IsLimitOrdinal κ) (host : Dj_host_d κ H)
    (low : ∀ ⦃x⦄, M.mem x H → Ra_bounded_d κ x → M.mem x X)
    (back : ∀ r, M.mem r X → Fn0_d κ κ r → M.mem r H) :
    ∃ G T F m, Dj_pool_d H κ H G ∧ Dj_real_d k κ X δ δ Y j H G T F ∧
      Dj_choice_d κ X G ∧ Dj_principal_d κ δ H G T F m ∧ Dj_bounded_map_d H T m := by
  obtain_dep ⟨_,_,oa,lev⟩ := host.2
  obtain_dep ⟨p,q,ph,qh,fp,fq,hit⟩ := ja_coordinates_l Z hw oa lev lk host.1
  have joint : Dj_directed_d κ δ j := fun _ _ =>
    s.combine_l Z (low ph (.inr fp.1)) (low qh (.inr fq.1)) fp fq hit
  obtain_dep ⟨G,pool⟩ := dj_pool_exists_l Z host H
  obtain_dep ⟨T,F,raw⟩ := wf.pool_raw_l C hw ch pool
  have real : Dj_real_d k κ X δ δ Y j H G T F :=
    ⟨pool.self_ext_l Z s joint kd low,pool.self_project_l Z back,pool.self_distinguish_l Z,raw⟩
  have choice : Dj_choice_d κ X G := pool.self_choice_l Z (fun _ rh rk => low rh (.inl rk))
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xh => pool.self_constant_l Z xh)
  exact ⟨G,T,F,m,pool,real,choice,main,host.trans_l Z,real.trans_l Z,main.1,
    real.principal_delta_l Z main choice⟩

end YesMetaZFC.SetTheory.InnerModel
