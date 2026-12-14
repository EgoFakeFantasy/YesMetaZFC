import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFirm
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReduct
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPackNames

/-! # 真下降点的单个首次缺码足以排除严格小壳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Dj_window_solid_d.window_base_fixed_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y) (ay : M.mem A Y)
    (th : M.mem θ Y) (ot : M.IsOrdinal θ) (rel : M.IsSetRelationOn I A θ)
    (query : Ra_s1_subset_d I ω d Y θ D) (miss : ¬ M.mem D Y)
    (solid : Dj_window_solid_d k ω A Y V) :
    ∃ p q v w T b L H j, M.mem p Y ∧ KPair_d M p A v ∧ KPair_d M q A w ∧
      (∀ x, M.mem x T ↔ M.mem x θ ∨ x = p) ∧
      M.IsOrdinal b ∧ Ra_order_value_d A b Y L ∧ Ra_sw_hull_d k ω V Y L T H ∧
      Spred_s1map_d I d S d S j sy.1 sy.1 ∧ M.IsSetBijectionFromTo I j Y H ∧
      (∀ x, M.mem x θ → Rd_entry_d x x j) ∧ Rd_entry_d q p j := by
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨u,a,i,s,uy,ay',iy,sy',probe⟩ := dj_window_probe_l Z hw oa ly sy amen (ty θ th) query
  obtain_dep ⟨z,stamp⟩ := solid.accept_l Z sy
  let names : Fin 6 → {x // M.mem x Y} := Fin.cases ⟨z,stamp.1⟩
    (Fin.cases ⟨θ,th⟩ (Fin.cases ⟨u,uy⟩ (Fin.cases ⟨a,ay'⟩
      (Fin.cases ⟨i,iy⟩ (fun _ => ⟨s,sy'⟩)))))
  obtain_dep ⟨v,vy,all⟩ := dj_window_mark_l Z oa ly sy.1.2.1 names
  obtain_dep ⟨p,tag⟩ := I.total A v
  have py := (ja_value_closed_l K oa ly).1 .opair A v A ay vy ay p (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨T,r,L,H,b,X,B,U,c,R,j,q,w,ν,seed,orr,order,hull,ob,_,lx,_,bij,
      _,_,_,sx,f,_,fix,qp,tag',ba,wv⟩ :=
    dj_window_primary_l Z hw oa ly ay sy amen ot.transitive (ty θ th) py tag
  have tx := ja_value_trans_l K lx
  have hit := all (fun y => ∃ x, Rd_entry_d x y j) ⟨w,wv⟩
    (fun h key => f.window_split_l Z sx sy tx ty h key)
  obtainₛ Q, sq := ⟪θ ×ₖ θ⟫
  have eq : B = A := (f.s0_l I).low_relation_l Z sx sy tx ty fix
    (ja_value_closed_l K ob lx).1 sq ba (by
      intro y yc
      obtain_dep ⟨l,t,lt⟩ := rel.1 y yc
      obtain ⟨le,te⟩ := rel.2 l t ⟨y,lt,yc⟩
      exact (sq y).mpr ⟨l,le,t,te,lt⟩)
  subst B
  have res := dj_window_recover_l Z (fun X B U => B = A → Dj_window_resident_d A Y V X U)
    hw oa ly sy amen stamp sx f tx (hit 0) ba rfl
  rcases res with ⟨rfl,rfl⟩ | ⟨γ,W,og,lw,xw,uw,close⟩
  · obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx sy
    exact ⟨p,q,v,w,T,r,L,H,j,py,tag,tag',seed,orr,order,hull,f,bij,fix,qp⟩
  obtain_dep ⟨ξ,eq⟩ := hit 1
  have get : ξ = θ := by
    refine Z.1.eq_of_same_members ξ θ ?_
    intro x
    refine ⟨fun h => ?_,fun h => ((f.s0_l I).mem_l k sx sy (fix x h) eq).mpr h⟩
    obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (tx ξ (f.inject.1.input_mem_of_pairMember eq) x h)
    have yt := ((f.s0_l I).mem_l k sx sy xy eq).mp h
    exact (f.inject.2 x y y xy (fix y yt)).symm ▸ yt
  subst ξ
  obtain_dep ⟨u',uu⟩ := hit 2
  obtain_dep ⟨a',aa⟩ := hit 3
  obtain_dep ⟨i',ii⟩ := hit 4
  obtain_dep ⟨s',ss⟩ := hit 5
  have read x : M.mem x D ↔ M.mem x θ ∧ Dj_cut_probe_d k X U x u' a' i' s' := by
    rw [probe x]
    exact and_congr_right fun xt => (f.probe_l Z sx sy tx ty (fix x xt) uu aa ii ss).symm
  have tw := ja_value_trans_l K lw X xw θ (f.inject.1.input_mem_of_pairMember eq)
  have dw := dj_window_inside_l Z og lw xw uw tw
    (f.inject.1.input_mem_of_pairMember uu) (f.inject.1.input_mem_of_pairMember aa)
    (f.inject.1.input_mem_of_pairMember ii) (f.inject.1.input_mem_of_pairMember ss) read
  exact (miss (close θ th D dw (fun x xd => ((read x).mp xd).1))).elim

end YesMetaZFC.SetTheory.InnerModel
