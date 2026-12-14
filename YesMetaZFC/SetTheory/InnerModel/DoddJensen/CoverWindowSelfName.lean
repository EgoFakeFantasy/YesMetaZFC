import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowReverseFinite
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowFiniteProgram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameGraph

/-! # 若抬升后仍在同一带谓词层，则参数原像亦给出全域原生低名

每个高像须有真实图 G 的一项，且该项的名字有低原像。
不假设低映射满射，不假设低域与原低层相等。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


variable {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "L" => smdl_structure_l I (R := S) lo.1.2.1

include r in
theoremₛ Dj_names_d.window_self_name_l
    (hw : M.IsOmega ω) (ty : M.TransitiveSet Y) (tr : M.TransitiveSet H)
    (yh : M.MemberSubset Y H) (ht : Ra_height_d θ Y) (lim : M.IsLimitOrdinal θ)
    (ph : M.mem p H) {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (good : ∀ x : L.Domain, M.mem x.val D →
      (Finite_d I ω x.val ∧ M.MemberSubset x.val θ) ∧
        ∀ y : N.Domain, Rd_entry_d x.val y.val G ↔
          Dj_read_name_d N φ ⟨p,ph⟩ ⟨x.val,yh _ x.property⟩ y)
    (sx : Spred_d I c X U R) (tx : M.TransitiveSet X) (xy : M.MemberSubset X Y)
    (f : Spred_s0map_d I c R d S j sx.1 lo.1)
    (m : Spred_s1map_d I l C l C g hi.1 hi.1)
    (agree : ∀ x y, Rd_entry_d x y j → Rd_entry_d x y g)
    (image : ∀ x y, Rd_entry_d x y g → ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a y G)
    (qp : Rd_entry_d q p g) : Ra_r1_gen_d k ω l H θ q := by
  have fn := fn0_function_l k r.fn
  refine dj_window_finite_program_l Z hw hi tr lim
    (fun t te => yh t ((ht t).mp te).1) (m.inject.1.input_mem_of_pairMember qp) hp cp ?_
  intro x xh
  obtain_dep ⟨y,_,gy⟩ := m.inject.1.2.2 x xh
  obtain_dep ⟨a,⟨b,ba⟩,ay⟩ := image x y gy
  have ad := fn.input_mem_of_pairMember ay
  obtain ⟨⟨af,al⟩,test⟩ := good ⟨a,r.sub _ ad⟩ ad
  obtain ⟨bf,bl⟩ := f.window_reverse_finite_l Z sx lo tx ty xy ht ba af al
  have ga := agree b a ba
  refine ⟨b,m.inject.1.input_mem_of_pairMember ga,bf,bl,?_⟩
  intro ξ eb eq
  obtain_dep ⟨v,vh,gv⟩ := m.inject.1.2.2 _ (ξ.bound 0).property
  let ρ : Env N 3 := ⟨Fin.cases ⟨v,vh⟩
    (Fin.cases ⟨a,yh _ (r.sub _ ad)⟩ (fun _ => ⟨p,ph⟩)),fun _ => ⟨p,ph⟩⟩
  have move i : Rd_entry_d (ξ.bound i).val (ρ.bound i).val g := by
    refine Fin.cases gv (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0)) i
    · exact eb.symm ▸ ga
    · exact eq.symm ▸ qp
  refine (m.source φ cp hp ξ ρ move).trans ((test ⟨v,vh⟩).symm.trans ?_)
  constructor
  · intro av
    have e := fn.1.2 a v y av ay
    exact m.inject.2 _ _ y (e ▸ gv) gy
  intro ex
  have e := m.inject.1.1.2 x v y (ex ▸ gv) gy
  exact e.symm ▸ ay


end YesMetaZFC.SetTheory.InnerModel
