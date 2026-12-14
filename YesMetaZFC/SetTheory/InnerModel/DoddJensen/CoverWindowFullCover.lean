import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowBadge
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReduct

/-! # 带锁的任意归约层：低序数全入壳或小基逃逸

允许事先规定任意一个附加实参（例如另一项固定询问的完整标记）。
只需已处在当前层的低窗口，缺码要求不在 E，不必不在上层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R σ Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Dj_window_locked_d.window_full_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y) (ay : M.mem A Y) (ey : M.mem η Y)
    (oe : M.IsOrdinal η) (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η)
    (se : M.mem σ η) (zs : M.mem ζ σ) (bs : M.mem β σ) (inc : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (query : Ra_s1_subset_d I ω d Y β D) (miss : ¬ M.mem D E)
    (lock : Dj_window_locked_d k ω A Y V) (qy : M.mem q Y) :
    (∃ p T r L H, M.mem p Y ∧
      (∀ x, M.mem x T ↔ M.mem x σ ∨ x = p) ∧ M.IsOrdinal r ∧ Ra_order_value_d A r Y L ∧
      Ra_sw_hull_d k ω V Y L T H ∧ M.MemberSubset η H ∧ M.mem q H) ∨
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q D ∧
        Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  have os := oe.mem se
  have ze := oe.transitive σ se ζ zs
  have be := oe.transitive σ se β bs
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨u,a,i,s,uy,ay',iy,sy',probe⟩ :=
    dj_window_probe_l Z hw oa ly sy amen (ty β (ty η ey β be)) query
  obtain_dep ⟨z,stamp⟩ := lock.open_l Z sy
  let w : Fin 7 → {x // M.mem x Y} := Fin.cases ⟨z,stamp.1⟩
    (Fin.cases ⟨η,ey⟩ (Fin.cases ⟨u,uy⟩ (Fin.cases ⟨a,ay'⟩
      (Fin.cases ⟨i,iy⟩ (Fin.cases ⟨s,sy'⟩ (fun _ => ⟨q,qy⟩))))))
  obtain_dep ⟨v,vy,all⟩ := dj_window_mark_l Z oa ly sy.1.2.1 w
  obtain_dep ⟨p,tag⟩ := I.total A v
  have py := (ja_value_closed_l K oa ly).1 .opair A v A ay vy ay p (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨T,r,L,H,b,X,B,V',c,R,j,p',w',ν,seed,orr,order,hull,ob,_,lx,_,bij,
      _,_,_,sx,f,_,fix,_,_,ba,wv⟩ :=
    dj_window_primary_l Z hw oa ly ay sy amen os.transitive (ty σ (ty η ey σ se)) py tag
  have tx := ja_value_trans_l K lx
  have hit := all (fun y => ∃ x, Rd_entry_d x y j) ⟨w',wv⟩
    (fun h key => f.window_split_l Z sx sy tx ty h key)
  have hu := dj_window_recover_l Z (fun _ B U => Ja_member_d B U) hw oa ly sy amen stamp sx f tx (hit 0) ba
  obtain_dep ⟨γ,ee⟩ := hit 1
  obtain_dep ⟨u',uu⟩ := hit 2
  obtain_dep ⟨a',aa⟩ := hit 3
  obtain_dep ⟨i',ii⟩ := hit 4
  obtain_dep ⟨s',ss⟩ := hit 5
  obtain_dep ⟨q',qq⟩ := hit 6
  have low x (xz : M.mem x ζ) := fix x (os.transitive ζ zs x xz)
  rcases f.window_alternatives_l Z sx sy ob lx hu ty oe ee (fix ζ zs)
      low le rel ba ze inc num be (fix β bs) uu aa ii ss probe miss with
    ⟨eq,_⟩ | ⟨_,_,Q',W,qe,rq,_,dq,wq,sub,bad⟩
  · subst γ
    have numbered ξ (xe : M.mem ξ η) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ := by
      obtain_dep ⟨e,eh,h⟩ := num ξ (le.low ξ xe)
      exact ⟨e,inc e eh,h⟩
    have pts := (f.window_fixed_l Z sx sy tx ty (ja_value_closed_l K ob lx).1 oe ee
      (fix ζ zs) low numbered).2
    exact .inl ⟨p,T,r,L,H,py,seed,orr,order,hull,
      fun x xe => bij.1.1.output_mem_of_pairMember (pts x xe),
      bij.1.1.output_mem_of_pairMember qq⟩
  exact .inr ⟨Q',W,qe,rq,dq,wq,sub,bad⟩

end YesMetaZFC.SetTheory.InnerModel
