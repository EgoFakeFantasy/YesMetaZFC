import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaLibrary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirMap

/-! # 高阶代表回到 K

不从代表的外部定义性推断它在 K。先把一次内部真值测试化为前驱层
中四份有界证书，再对 K 内的方块作分离。由此可使用整库的长良基性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G f : M.Domain}

variable (k : M.Models KP) in
private set_predicate Dj_sigma_cell_d / dj_sigma_cell_m (κ X R a i s p) in M using k, k.1 :=
  ⟪∃ x ∈ κ, ∃ y ∈ X, kpair0_sat_l(p,x,y) ∧
    ∃ U ∈ X, ∃ D ∈ X, ∃ S ∈ X, ∃ W ∈ X, Ra_cut_d(R,U,D) ∧ Ra_swc_d(y,U,D,S,W,x,a,i,s)⟫

private theoremₛ dj_sigma_cell_delta_l {d} (κ X R a i s p : Term d) :
    (dj_sigma_cell_m κ X R a i s p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj
      (ra_cut_delta_l ..) (ra_swc_delta_l ..))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 因 X 自身属于 K，层内有界的真值证书足以在 K 中分离整张代表图。
这里不假设 X 收集全体输出。 -/
theoremₛ Dj_sigma_pool_d.core_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X R E)
    (cx : Dj_core_d k ω X) (cr : Dj_core_d k ω R) (kx : M.mem κ X)
    (pool : Dj_sigma_pool_d k ω κ c X G) (fg : M.mem f G) : Dj_core_d k ω f := by
  obtain_dep ⟨fn,a,n,F,r,i,b,s,ha,iw,bw,fs,run⟩ := (pool f).mp fg
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx kx ha iw bw fs
  have tr := ja_value_trans_l K lx
  let χ : Delta0UnarySchema 6 := {
    code := closedₛ dj_sigma_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ dj_sigma_cell_delta_l .. }
  let ξ : Env M 6 := ⟨fun j => [κ,X,R,a,i,s].get j,fun _ => κ⟩
  have read p : χ.toUnarySchema.denote ξ p ↔ Dj_sigma_cell_d k κ X R a i s p := by
    simp only [χ,schema_read,dj_sigma_cell_sat_l k]
    rfl
  obtain_dep ⟨Q,sq⟩ := KP.kprod_exists_l k κ X
  have ct := (cx.transitive_l Z kx).product_l Z hw cx sq
  obtain_dep ⟨g,cg,cut⟩ := ct.sep_l Z hw χ ξ (Fin.cases (cx.transitive_l Z kx)
    (Fin.cases cx (Fin.cases cr (Fin.cases (cx.transitive_l Z ax)
      (Fin.cases (cx.transitive_l Z ix) (Fin.cases (cx.transitive_l Z sx) (fun i => Fin.elim0 i)))))))
  have eq : g = f := by
    apply Z.1.eq_of_same_members
    intro p
    refine ((cut p).trans (and_congr_right fun _ => read p)).trans ⟨?_,?_⟩
    · rintro ⟨_,x,xk,y,yx,tag,U,ux,D,dx,S,tx,W,wx,rs,wit⟩
      have truth := (ja_s1_witness_cert_l Z hw oa lx src (fun _ _ => Iff.rfl) ha ax (tr _ kx _ xk) iw
        yx (s := s)).mpr ⟨⟨U,ux⟩,⟨D,dx⟩,⟨S,tx⟩,⟨W,wx⟩,rs,wit⟩
      obtain_dep ⟨p',tag',pf⟩ := (run x xk y yx).mpr truth
      exact kpair_unique_l M Z.1 tag' tag ▸ pf
    · intro pf
      obtain_dep ⟨x,xk,y,yx,tag⟩ := fn.1 p pf
      have truth := (run x xk y yx).mp ⟨p,tag,pf⟩
      obtain_dep ⟨U,D,S,W,rs,wit⟩ :=
        (ja_s1_witness_cert_l Z hw oa lx src (fun _ _ => Iff.rfl) ha ax (tr _ kx _ xk) iw yx).mp truth
      exact ⟨(sq p).mpr ⟨x,xk,y,yx,tag⟩,x,xk,y,yx,tag,U.val,U.property,D.val,D.property,
        S.val,S.property,W.val,W.property,rs,wit⟩
  exact eq ▸ cg

section Collapse
variable {δ j : M.Domain} (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

/-- 原层外的代表不一定属于原层库存；将它们逐项放入 K 库存再限制良基关系。 -/
theoremₛ Dj_long_wf_d.sigma_raw_l (hw : M.IsOmega ω)
    (wf : Dj_long_wf_d l ω κ j δ) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d J c X R E)
    (cx : Dj_core_d l ω X) (cr : Dj_core_d l ω R) (kx : M.mem κ X)
    (pool : Dj_sigma_pool_d l ω κ c X G) :
    ∃ T F, Dj_ext_raw_d l κ δ j G T F := by
  obtain_dep ⟨G',stock,_⟩ := dj_core_stock_l C hw (cx.transitive_l z kx) cx
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ U, _rel, read := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using J
  obtainₛ Q, sq := ⟪G' ×ₖ δ⟫
  obtainₛ S, _high, test := ⟪x,y ∈ Q | Dj_ext_edge_d(κ,j,x,y)⟫ using J
  have bq : M.MemberSubset B Q := by
    intro t tb
    obtain_dep ⟨f,fg,x,xd,tag⟩ := (prod t).mp tb
    exact (sq t).mpr ⟨f,(stock.read f).mpr ⟨((pool f).mp fg).1,
      pool.core_l z hw oa lx src cx cr kx fg⟩,x,xd,tag⟩
  have bound : Wf_rel_d B U := by
    intro T tb ne
    obtain_dep ⟨x,xt,least⟩ := wf cx (ja_value_trans_l (ZF.models_kpi_l z) lx) kx stock.read sq test T
      (fun y yt => bq y (tb y yt)) ne
    exact ⟨x,xt,fun y yt yx => least y yt ((test y x).mpr
      ⟨bq y (tb y yt),bq x (tb x xt),((read y x).mp yx).2.2⟩)⟩
  obtain_dep ⟨T,F,col⟩ := wc_map_exists_l z bound
  exact ⟨T,F,B,U,prod,read,col⟩

end Collapse
end YesMetaZFC.SetTheory.InnerModel
