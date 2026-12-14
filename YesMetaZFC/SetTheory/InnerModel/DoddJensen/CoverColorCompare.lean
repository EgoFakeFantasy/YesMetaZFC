import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorRoute

/-! # 同一投影系上两个库存的实际坍塌

高层代表可能不来自低层。若它表示低层代表的成员，
则只将该代表值在低层的行截回；二元投影保证所得项在原高层内等值。
然后对模型中反例集取 ∈-极小元，证明两张图在低代表上逐值一致。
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


omit lo in
theoremₛ Dj_real_d.clip_member_l {u v} {a : Dj_term_m U δ}
    (av : a.value H v) (up : ∀ i x, Rd_entry_d i x a.fn → M.MemberSubset x X)
    (uv : M.mem u v) : ∃ g : Dj_term_m G δ, Dj_realize_d H g.fn g.pt u := by
  obtain_dep ⟨b,bu⟩ := hi.onto_l Z ((hi.trans_l Z) _ (hi.bound_l Z av) _ uv)
  have yes := (hi.member_l Z bu av).mp uv
  obtain_dep ⟨g,gg,fixed⟩ := clip _ b.member
  let c : Dj_term_m U δ := ⟨g,b.pt,inc g gg,b.index⟩
  obtain_dep ⟨w,_,cw⟩ := hi.value_l Z c
  have eq : u = w := by
    refine (hi.eq_l Z bu cw).mpr ?_
    obtain_dep ⟨ξ,p,q,xd,bp,aq⟩ := hi.joint b.index a.index
    apply (hi.test_l Z xd bp bp (hi.equal _ _ b.member c.member)).mpr
    refine (hi.pull_two_l Z xd bp aq yes).mono_l ?_
    rintro t ⟨i,r,ti,_,x,y,ix,ry,xy⟩ i' i'' ti' ti''
    have h := (fn0_function_l k bp.1).1.2
    exact ⟨x,x,h t i i' ti ti' ▸ ix,h t i i'' ti ti'' ▸ fixed i x ix (up r y ry x xy),rfl⟩
  exact ⟨⟨g,b.pt,gg,b.index⟩,eq.symm ▸ cw⟩

theoremₛ Dj_real_d.clip_agree_l (tx : M.TransitiveSet X)
    {g ξ y} (gg : M.mem g G) (xd : M.mem ξ δ) (gy : Dj_realize_d F g ξ y) :
    Dj_realize_d H g ξ y := by
  obtainₛ W, sep := ⟪t ∈ T | ∃ f ∈ G, ∃ η ∈ δ,
    Dj_realize_d(F,f,η,t) ∧ ¬ Dj_realize_d(H,f,η,t)⟫ via Z
  apply Classical.byContradiction
  intro fail
  have yw : M.mem y W :=
    (sep y).mpr ⟨lo.bound_l Z (x := ⟨g,ξ,gg,xd⟩) gy,g,gg,ξ,xd,gy,fail⟩
  obtain_dep ⟨u,uw,mn⟩ := KP.mem_minimal_exists_d k (show ∃ z, M.mem z W from ⟨y,yw⟩)
  obtain_dep ⟨_,f,fg,η,ed,fu,no⟩ := (sep u).mp uw
  let a : Dj_term_m G δ := ⟨f,η,fg,ed⟩
  let b : Dj_term_m U δ := ⟨f,η,inc f fg,ed⟩
  obtain_dep ⟨v,_,bv⟩ := hi.value_l Z b
  have below (r : Dj_term_m G δ) {z} (rz : r.value F z) (zu : M.mem z u) :
      Dj_realize_d H r.fn r.pt z :=
    Classical.byContradiction fun bad => mn z ((sep z).mpr
      ⟨lo.bound_l Z rz,_,r.member,_,r.index,rz,bad⟩) zu
  apply no
  have eq : u = v := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zu
      obtain_dep ⟨r,rz⟩ := lo.onto_l Z ((lo.trans_l Z) _ (lo.bound_l Z (x:=a) fu) _ zu)
      let t : Dj_term_m U δ := ⟨r.fn,r.pt,inc _ r.member,r.index⟩
      exact (hi.member_l Z (x:=t) (below r rz zu) bv).mpr ((lo.member_l Z (y:=a) rz fu).mp zu)
    · intro zv
      obtain_dep ⟨r,rz⟩ := hi.clip_member_l Z inc clip bv
        (fun _ _ ix => tx _ ((lo.functions _ fg).bound_l ix).2) zv
      let t : Dj_term_m U δ := ⟨r.fn,r.pt,inc _ r.member,r.index⟩
      obtain_dep ⟨w,_,rw⟩ := lo.value_l Z r
      have wu := (lo.member_l Z (y:=a) rw fu).mpr ((hi.member_l Z (x:=t) rz bv).mp zv)
      have zw := (hi.eq_l Z (x:=t) (y:=t) rz (below r rw wu)).mpr (hi.refl_l Z t)
      exact zw.symm ▸ wu
  exact eq.symm ▸ bv

end YesMetaZFC.SetTheory.InnerModel
