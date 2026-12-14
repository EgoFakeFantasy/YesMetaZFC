import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowLocator
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFiniteProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite

/-! # 同高自映射的有限名反演

无需先认定参数不动；其真实原像就是生成参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_sw_hull_d.window_self_l {v b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (ob : M.IsOrdinal β) (lb : Ja_value_d A β B) (ht : Ra_height_d θ B)
    (sub : M.MemberSubset B X) (lim : M.IsLimitOrdinal θ)
    (px : M.mem p X) (tag : KPair_d M p A v)
    (ordb : M.IsOrdinal b) (ord : Ra_order_value_d A b X L)
    (seed : ∀ x, M.mem x T ↔ M.mem x θ ∨ x = p)
    (h : Ra_sw_hull_d k ω U X L T H)
    (f : Spred_s1map_d I c R c R j sx.1 sx.1)
    (bij : M.IsSetBijectionFromTo I j X H)
    (fix : ∀ x, M.mem x θ → Rd_entry_d x x j)
    (qp : Rd_entry_d q p j) :
    Ra_r1_gen_d k ω c X θ q := by
  let N := smdl_structure_l I (R := R) sx.1.2.1
  have tx := ja_value_trans_l K lx
  have low : M.MemberSubset θ B := fun z zt => ((ht z).mp zt).1
  have nb : M.MemberSubset ω B := fun i iw => low i (ra_limit_omega_l Z hw lim i iw)
  have nx : M.MemberSubset ω X := fun i iw => sub i (nb i iw)
  have known := h.window_known_l Z hw oa lx sx amen sub (ja_value_closed_l K ob lb).1 nb
    px tag ordb ord (fun x xt => ((seed x).mp xt).imp_left (low x))
  obtain_dep ⟨φ,hp,cp,names⟩ := dj_window_locator_l Z hw oa lx sx amen ob lb ht sub nb px tag
  refine dj_window_finite_program_l Z hw sx tx lim (fun i it => sub i (low i it))
    (f.inject.1.input_mem_of_pairMember qp) hp cp ?_
  intro x xh
  obtain_dep ⟨y,yh,xy⟩ := bij.1.1.2.2 x xh
  obtain_dep ⟨a,ab,fin,part,test⟩ := names y (known y yh)
  have ax := sub a ab
  obtain_dep ⟨a',_,aa⟩ := f.inject.1.2.2 a ax
  have spec := ((f.s0_l I).finite_image_l Z hw sx sx tx tx
    (ja_value_closed_l K oa lx).1 nx aa fin).2
  have eq := Z.1.eq_of_same_members a' a fun z =>
    (spec z).trans ⟨fun ⟨u,ua,uz⟩ =>
      f.inject.1.1.2 u u z (fix u (part u ua)) uz ▸ ua,fun za => ⟨z,za,fix z (part z za)⟩⟩
  subst a'
  refine ⟨a,ax,fin,part,?_⟩
  intro ξ eta eq
  obtain_dep ⟨v',vh,gv⟩ := f.inject.1.2.2 _ (ξ.bound 0).property
  let ρ : Env N 3 := ⟨Fin.cases ⟨v',vh⟩
    (Fin.cases ⟨a,ax⟩ (fun _ => ⟨p,px⟩)),fun _ => ⟨p,px⟩⟩
  have move i : Rd_entry_d (ξ.bound i).val (ρ.bound i).val j := by
    refine Fin.cases gv (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0)) i
    · exact eta.symm ▸ aa
    · exact eq.symm ▸ qp
  refine (f.source φ cp hp ξ ρ move).trans ((test ρ rfl rfl).trans ?_)
  change v' = y ↔ _
  exact ⟨fun e => f.inject.2 _ _ y (e ▸ gv) xy,
    fun e => f.inject.1.1.2 _ v' y (e ▸ gv) xy⟩

end YesMetaZFC.SetTheory.InnerModel
