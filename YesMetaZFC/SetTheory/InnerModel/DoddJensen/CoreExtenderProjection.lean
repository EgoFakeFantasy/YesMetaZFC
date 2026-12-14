import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderFirstSupport

/-! # 不预设完整原像的坐标投影

在源层上分离检验关系的矩形逆像，只用 Δ₀ 保持即可拉回任一双坐标正检验。
任意高的 K 代表仍在 K 中预合成，不把它们或它们的比较矩阵假定为源层元素。
在低载体上取所有投影代表组成的集合，故不用元理论选择截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ α β θ j X Y G A : M.Domain}

section
variable (a : Extensional M)
private set_predicate Dj_rect_row_d / dj_rect_row_m (κ p q E i l) in M using a :=
  ⟪∃ x ∈ κ, ∃ y ∈ κ, rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(l,y,q) ∧ rd_entry0_sat_l(x,y,E)⟫

private set_predicate Dj_rect_d / dj_rect_m (κ p q E t) in M using a :=
  ⟪∃ i ∈ κ, ∃ l ∈ κ, kpair0_sat_l(t,i,l) ∧ Dj_rect_row_d(κ,p,q,E,i,l)⟫

private set_predicate Dj_rect_rule_d / dj_rect_rule_m (κ p q E R) in M using a :=
  ⟪∀ i ∈ κ, ∀ l ∈ κ, Dj_rect_row_d(κ,p,q,E,i,l) → rd_entry0_sat_l(i,l,R)⟫

private set_predicate Dj_project_term_d / dj_project_term_m (κ A j t u) in M using a :=
  ⟪∃ f ξ g ζ p P, kpair0_sat_l(t,f,ξ) ∧ kpair0_sat_l(u,g,ζ) ∧ Fn0_d(κ,κ,p) ∧
    rd_entry0_sat_l(p,P,j) ∧ rd_entry0_sat_l(ζ,ξ,P) ∧ Cp0_d(κ,κ,A,p,f,g)⟫
end

private theoremₛ dj_rect_row_delta_l {n} (κ p q E i l : Term n) :
    (dj_rect_row_m κ p q E i l).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

private theoremₛ dj_rect_delta_l {n} (κ p q E t : Term n) :
    (dj_rect_m κ p q E t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (dj_rect_row_delta_l ..)))

private theoremₛ dj_rect_rule_delta_l {n} (κ p q E R : Term n) :
    (dj_rect_rule_m κ p q E R).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (dj_rect_row_delta_l ..) (rd_entry0_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "l" => ZF.modelsKP Z
local_alias "J" => kp_pair_l l

/-- 不要求两条投影来自同一个坐标，也不要求 P 的完整比较表属于 X。 -/
theoremₛ Dj_frame_d.pull_rect_l (s : Dj_frame_d l κ X θ Y j)
    {ξ η u v p q} {P : M.Domain → M.Domain → Prop} (ut : M.mem u θ) (vt : M.mem v θ)
    (xp : Dj_proj_d κ j u ξ p) (yq : Dj_proj_d κ j v η q) (hit : Dj_two_d κ j ξ η P) :
    Dj_two_d κ j u v (fun i t => ∃ x y, Rd_entry_d i x p ∧ Rd_entry_d t y q ∧ P x y) := by
  obtain_dep ⟨fp,p',pp,ux⟩ := xp
  obtain_dep ⟨fq,q',qq,vy⟩ := yq
  obtain_dep ⟨E,F,ef,xy,all⟩ := hit
  have fn := s.inject.1
  have kx := fn.input_mem_of_pairMember s.move
  obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l l s.closed kx kx
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ dj_rect_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ dj_rect_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases κ (Fin.cases p (Fin.cases q (fun _ => E))),fun _ => κ⟩
  have sat t : φ.denote ρ t ↔ Dj_rect_d κ p q E t := readₛ dj_rect_sat_l Z.1 ..
  obtain_dep ⟨R,rx,cut⟩ := s.sep qx φ ρ (Fin.cases kx (Fin.cases (fn.input_mem_of_pairMember pp)
    (Fin.cases (fn.input_mem_of_pairMember qq) (fun _ => fn.input_mem_of_pairMember ef))))
  have rule : Dj_rect_rule_d κ p q E R := by
    intro i ik t tk val
    obtain_dep ⟨w,tag⟩ := J.total i t
    exact ⟨w,tag,(cut w).mpr ⟨(sq w).mpr ⟨i,ik,t,tk,tag⟩,(sat w).mpr ⟨i,ik,t,tk,tag,val⟩⟩⟩
  obtain_dep ⟨S,_,rs⟩ := fn.2.2 R rx
  let ψ : Formula 1 5 := dj_rect_rule_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let τ (a b c d e : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e)))),fun _ => a⟩
  have read a b c d e : Formula.satisfies (τ a b c d e) ψ ↔ Dj_rect_rule_d a b c d e :=
    dj_rect_rule_sat_l Z.1 ..
  have abs := s.delta (p := ψ) (dj_rect_rule_delta_l ..)
    (by simp -implicitDefEqProofs [ψ])
    (τ κ p q E R) (τ θ p' q' F S) (Fin.cases s.move (Fin.cases pp (Fin.cases qq (Fin.cases ef (fun _ => rs)))))
  have dst := (read θ p' q' F S).mp (abs.mp ((read κ p q E R).mpr rule))
  refine ⟨R,S,rs,dst u ut v vt ⟨ξ,((s.function_l Z pp fp).bound_l ux).2,η,
    ((s.function_l Z qq fq).bound_l vy).2,ux,vy,xy⟩,?_⟩
  rintro i _ t _ ⟨w,tag,wr⟩
  obtain_dep ⟨i',_,t',_,tag',x,xk,y,yk,ix,ty,val⟩ := (sat w).mp ((cut w).mp wr).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact ⟨x,y,ix,ty,all x xk y yk val⟩

variable (C : M.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (s : Dj_frame_d k κ X θ Y j)
include hw s

/-- 由 α 上的投影生成的 β 继承良基性；α、β 都不要求本身有向。 -/
theoremₛ Dj_frame_d.project_wf_l (cx : Dj_core_d k ω X) (at' : M.MemberSubset α θ)
    (proj : ∀ ξ, M.mem ξ β → ∃ ζ p, M.mem ζ α ∧ Dj_proj_d κ j ζ ξ p)
    (wf : Dj_long_wf_d k ω κ j α) : Dj_long_wf_d k ω κ j β := by
  intro A G D R ca ta ka sp prod edge H sub ne
  have ck := ca.transitive_l W ka
  have stock : Dj_stock_d κ A G (Dj_core_d k ω) :=
    ⟨⟨ck,fun _ cu => cu.sep_l W hw,fun _ cv => ck.uniform_l C hw cv⟩,sp⟩
  have pre : Dj_projectable_d κ X A G :=
    stock.reindex_l W ca (fun _ h => h) (fun _ px _ => cx.transitive_l W px)
  obtainₛ B,low := ⟪G ×ₖ α⟫
  obtainₛ S,_rel,test := ⟪p,q ∈ B | Dj_ext_edge_d(κ,j,p,q)⟫ using I
  obtainₛ U,cut := ⟪q ∈ B | ∃ p ∈ H, Dj_project_term_d(κ,A,j,p,q)⟫
  have lift t (th : M.mem t H) : ∃ u, M.mem u U ∧ Dj_project_term_d κ A j t u := by
    obtain_dep ⟨f,fg,ξ,xb,tag⟩ := (prod t).mp (sub t th)
    obtain_dep ⟨ζ,p,za,fp,P,pp,zx⟩ := proj ξ xb
    obtain_dep ⟨g,gg,comp⟩ := pre p f (s.inject.1.input_mem_of_pairMember pp) fp fg
    obtain_dep ⟨u,tag'⟩ := I.total g ζ
    have same : Dj_project_term_d κ A j t u := ⟨f,ξ,g,ζ,p,P,tag,tag',fp,pp,zx,comp⟩
    exact ⟨u,(cut u).mpr ⟨(low u).mpr ⟨g,gg,ζ,za,tag'⟩,t,th,same⟩,same⟩
  obtain_dep ⟨p,ph⟩ := ne
  obtain_dep ⟨q,qu,_⟩ := lift p ph
  obtain_dep ⟨v,vu,min⟩ := wf ca ta ka sp low test U (fun t tu => ((cut t).mp tu).1) ⟨q,qu⟩
  obtain_dep ⟨vb,w,wh,f,ξ,g,ζ,e,E,tag,lowtag,fe,ee,zx,comp⟩ := (cut v).mp vu
  obtain_dep ⟨f₀,fg,ξ₀,xb,wx⟩ := (prod w).mp (sub w wh)
  obtain_dep ⟨_,gg,_,za,vy⟩ := (low v).mp vb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag wx
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M lowtag vy
  refine ⟨w,wh,fun a ah aw => ?_⟩
  obtain_dep ⟨b,bu,h,η,t,υ,r,R',tag',lowtag',fr,rr,uy,comp'⟩ := lift a ah
  have bb := ((cut b).mp bu).1
  obtain_dep ⟨_,hg,_,yb,ax⟩ := (prod a).mp (sub a ah)
  obtain_dep ⟨_,tg,_,ua,by'⟩ := (low b).mp bb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' ax
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M lowtag' by'
  let x : Dj_term_m G β := ⟨f,ξ,fg,xb⟩
  let y : Dj_term_m G α := ⟨g,ζ,gg,za⟩
  let x' : Dj_term_m G β := ⟨h,η,hg,yb⟩
  let y' : Dj_term_m G α := ⟨t,υ,tg,ua⟩
  have lt := (Dj_term_m.test_iff_l (x := x') (y := x) tag' tag).mp ((edge a w).mp aw).2.2
  obtain_dep ⟨T,V,tv,hit,read⟩ := s.pull_rect_l W (at' _ ua) (at' _ za)
    ⟨fr,R',rr,uy⟩ ⟨fe,E,ee,zx⟩ lt
  apply min b bu
  refine (test b v).mpr ⟨bb,vb,(Dj_term_m.test_iff_l (x := y') (y := y) lowtag' lowtag).mpr
    ⟨T,V,tv,hit,?_⟩⟩
  intro i ik u uk iu
  obtain_dep ⟨x,y,ix,uy,v,w,xv,yw,vw⟩ := read i ik u uk iu
  exact ⟨v,w,(comp'.value_l fr ((sp h).mp hg).1 ix).mpr xv,(comp.value_l fe ((sp f).mp fg).1 uy).mpr yw,vw⟩

/-- 若 θ 以下每个序数都能投影出所有更低坐标，则每条内部可数列由单坐标支配。 -/
theoremₛ Dj_frame_d.singletons_iff_l {μ} (cl : Dj_core_d k ω X)
    (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I θ μ)
    (proj : ∀ ξ, M.mem ξ θ → ∀ ζ, M.mem ζ ξ → ∃ p, Dj_proj_d κ j ξ ζ p) :
    Dj_long_wf_d k ω κ j θ ↔
      ∀ u, M.mem u θ → ∀ P, (∀ x, M.mem x P ↔ x = u) → Dj_long_wf_d k ω κ j P := by
  have ck := cl.transitive_l W (s.inject.1.input_mem_of_pairMember s.move)
  constructor
  · intro wf u ud P one
    apply s.project_wf_l C hw cl (fun _ h => h) _ wf
    intro x xp
    obtain rfl := (one x).mp xp
    obtain_dep ⟨p,pr,_⟩ := s.identity_l W ud
    exact ⟨x,p,ud,pr⟩
  intro single
  apply dj_long_wf_directed_l C hw ck
  intro T fn
  obtainₛ U, ran := ⟪ranₛ(T)⟫ via fn0_function_l k fn
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  obtain_dep ⟨u,ud,bound⟩ := (reg.range_bounded_of_domain_mem W I wd (fn0_function_l k fn) ran).exists_bound
  obtainₛ P, one := ⟪{u}⟫
  refine ⟨U,fn.retarget_l (fun n x nx => (ran x).mpr ⟨n,nx⟩),
    s.project_wf_l C hw cl (fun x xp => ((one x).mp xp).symm ▸ ud) ?_ (single u ud P one)⟩
  intro x xu
  rcases bound x xu with same | xu'
  · obtain rfl := same
    obtain_dep ⟨p,pr,_⟩ := s.identity_l W ud
    exact ⟨x,p,(one x).mpr rfl,pr⟩
  obtain_dep ⟨p,pr⟩ := proj _ ud _ xu'
  exact ⟨u,p,(one u).mpr rfl,pr⟩


omit s hw in
/-- 只缩小用于检验的图，不改代表函数、支撑或序数指标。 -/
theoremₛ Dj_long_wf_d.subgraph_l {r : M.Domain} (ck : Dj_core_d k ω κ)
    (hw' : M.IsOmega ω) (wf : Dj_long_wf_d k ω κ j δ)
    (sub : ∀ ⦃u v⦄, Rd_entry_d u v r → Rd_entry_d u v j) :
    Dj_long_wf_d k ω κ r δ := by
  apply (dj_long_wf_iff_l C hw' ck).mpr
  rintro α oa ⟨F,T,tn,fn,rows,less⟩
  apply wf.no_chain_l (F := F) (T := T) C hw' ck oa
  refine ⟨tn,fn,rows,?_⟩
  intro n m f g x y mn nf mg nx my'
  obtain_dep ⟨P,Q,pq,hit,drop⟩ := less n m f g x y mn nf mg nx my'
  exact ⟨P,Q,sub pq,hit,drop⟩

end YesMetaZFC.SetTheory.InnerModel
