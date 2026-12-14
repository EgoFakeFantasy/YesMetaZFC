import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorCompare

/-! # 主码所选的目标层恰是低层的实际坍塌

若源层严格下降，用常值代表读出整个低层域；
若高度未降，以逐行截回证明两套代表给出同一个域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L δ Y j X G T F C U V H m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (lo : Dj_real_d k κ L δ δ Y j X G T F)
  (hi : Dj_real_d k κ L δ δ Y j C U V H)
  (inc : M.MemberSubset G U)
  (clip : ∀ h, M.mem h U → ∃ g, M.mem g G ∧
    ∀ i y, Rd_entry_d i y h → M.mem y X → Rd_entry_d i y g)

include lo hi inc clip


theoremₛ Dj_real_d.clip_target_l (tx : M.TransitiveSet X)
    (main : Dj_principal_d κ δ C U V H m) {B}
    (lev : X = C ∧ B = V ∨ Rd_entry_d X B m) : T = B := by
  have eq (r : Dj_term_m G δ) {z} (rz : Dj_realize_d H r.fn r.pt z) : M.mem z T := by
    obtain_dep ⟨w,wt,rw⟩ := lo.value_l Z r
    let t : Dj_term_m U δ := ⟨r.fn,r.pt,inc _ r.member,r.index⟩
    have zw : z = w := (hi.eq_l Z (x:=t) (y:=t) rz
      (lo.clip_agree_l Z hi inc clip tx r.member r.index rw)).mpr (hi.refl_l Z t)
    exact zw.symm ▸ wt
  apply Z.1.eq_of_same_members
  intro z
  rcases lev with ⟨xc,rfl⟩ | xb
  · constructor
    · intro zt
      obtain_dep ⟨r,rz⟩ := lo.onto_l Z zt
      exact hi.bound_l Z (x:=⟨r.fn,r.pt,inc _ r.member,r.index⟩)
        (lo.clip_agree_l Z hi inc clip tx r.member r.index rz)
    · intro zv
      obtain_dep ⟨r,rz⟩ := hi.onto_l Z zv
      obtain_dep ⟨g,gg,same⟩ := clip _ r.member
      let t : Dj_term_m U δ := ⟨g,r.pt,inc _ gg,r.index⟩
      obtain_dep ⟨w,_,tw⟩ := hi.value_l Z t
      have zw : z = w := by
        apply (hi.eq_l Z rz tw).mpr
        obtain_dep ⟨p,xp,_⟩ := hi.identity_l Z r.index
        apply (hi.test_l Z r.index xp xp (hi.equal _ _ r.member t.member)).mpr
        refine (hi.principal_l Z r.index).mono_l ?_
        intro i _ u v iu iv
        obtain_dep ⟨x,xc',ux⟩ := (hi.functions _ r.member).2.1 u (xp.1.bound_l iu).2
        exact ⟨x,x,ux,(fn0_function_l k xp.1).1.2 i u v iu iv ▸
          same u x ux (xc.symm ▸ xc'),rfl⟩
      exact zw.symm ▸ eq ⟨g,r.pt,gg,r.index⟩ tw
  · obtain_dep ⟨h,hu,con,_⟩ := ((main.2 _ _).mp xb).2
    constructor
    · intro zt
      obtain_dep ⟨r,rz⟩ := lo.onto_l Z zt
      let a : Dj_term_m U δ := ⟨h,r.pt,hu,r.index⟩
      let t : Dj_term_m U δ := ⟨r.fn,r.pt,inc _ r.member,r.index⟩
      have ab : a.value H B := hi.const_at_l Z main r.index hu con xb
      have tz : t.value H z := lo.clip_agree_l Z hi inc clip tx r.member r.index rz
      apply (hi.member_l Z tz ab).mpr
      obtain_dep ⟨p,xp,_⟩ := hi.identity_l Z r.index
      apply (hi.test_l Z r.index xp xp (hi.member _ _ t.member a.member)).mpr
      refine (hi.principal_l Z r.index).mono_l ?_
      intro i _ u v iu iv
      obtain_dep ⟨x,xx,ux⟩ := (lo.functions _ r.member).2.1 u (xp.1.bound_l iu).2
      exact ⟨x,X,ux,con _ (xp.1.bound_l iv).2,xx⟩
    · intro zb
      obtain_dep ⟨ξ,xd⟩ := hi.ne
      let a : Dj_term_m U δ := ⟨h,ξ,hu,xd⟩
      have ab : a.value H B := hi.const_at_l Z main xd hu con xb
      obtain_dep ⟨r,rz⟩ := hi.clip_member_l Z inc clip ab (by
        intro i x ix
        have e := (fn0_function_l k (hi.functions _ hu)).1.2 i X x
          (con _ ((hi.functions _ hu).bound_l ix).1) ix
        exact e ▸ (show M.MemberSubset X X from fun _ w => w)) zb
      exact eq r rz

end YesMetaZFC.SetTheory.InnerModel
