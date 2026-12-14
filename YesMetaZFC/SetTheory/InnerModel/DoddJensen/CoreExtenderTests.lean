import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWellFounded

/-! # 长超幂下降只依赖一张内部可数的有界关系表

先把每个正检验裁至 κ × κ，再在背景中对 ω 作一次公式选择。
不要求整列代表、支撑或序数值域落在较小的源层里。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X δ Y j F T α Q : M.Domain}

section
variable (a : Extensional M)
private set_predicate Dj_drop_matrix_d / dj_drop_matrix_m (κ j F T Q n R) in M using a :=
  ⟪(∀ p ∈ R, p ∈ Q) ∧ ∃ m f g ξ η S, KP.succ0_sat_l(m,n) ∧
    rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(m,g,F) ∧ rd_entry0_sat_l(n,ξ,T) ∧
    rd_entry0_sat_l(m,η,T) ∧ rd_entry0_sat_l(R,S,j) ∧ rd_entry0_sat_l(η,ξ,S) ∧
    ∀ i ∈ κ, ∀ t ∈ κ, rd_entry0_sat_l(i,t,R) →
      ∃ x y, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(t,y,f) ∧ x ∈ y⟫
end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private theoremₛ Dj_frame_d.test_domain_l {R S} (s : Dj_frame_d k κ X δ Y j)
    (rs : Rd_entry_d R S j) :
    (∀ p, M.mem p R → ∃ i, M.mem i κ ∧ ∃ t, M.mem t κ ∧ KPair_d M p i t) ↔
    (∀ p, M.mem p S → ∃ i, M.mem i δ ∧ ∃ t, M.mem t δ ∧ KPair_d M p i t) := by
  let φ : Formula 1 2 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 3) (kpair0_m (.bound 2) (.bound 1) .newest)))
  let ρ (A B : M.Domain) : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => A⟩
  have sat A B : Formula.satisfies (ρ A B) φ ↔
      ∀ p, M.mem p A → ∃ i, M.mem i B ∧ ∃ t, M.mem t B ∧ KPair_d M p i t := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
    rfl
  have eq := s.delta (p := φ) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (by simp -implicitDefEqProofs [φ]) (ρ R κ) (ρ S δ) (Fin.cases rs (fun _ => s.move))
  exact (sat R κ).symm.trans (eq.trans (sat S δ))

private theoremₛ Dj_frame_d.test_read_l {R S i t} (s : Dj_frame_d k κ X δ Y j)
    (rs : Rd_entry_d R S j) (ii : Rd_entry_d i i j) (tt : Rd_entry_d t t j) :
    Rd_entry_d i t R ↔ Rd_entry_d i t S := by
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (A : M.Domain) : Env M 3 := ⟨Fin.cases i (Fin.cases t (fun _ => A)),fun _ => i⟩
  have sat A : Formula.satisfies (ρ A) φ ↔ Rd_entry_d i t A := rd_entry0_sat_l Z.1 ..
  have eq := s.delta (p := φ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ R) (ρ S) (Fin.cases ii (Fin.cases tt (fun _ => rs)))
  exact (sat R).symm.trans (eq.trans (sat S))

/-- 两个不同源、不同目标的映射只要都搬动 κ 至 δ，且固定所有较小坐标，
则同一个目标检验有且只有原来的有界关系作原像。 -/
theoremₛ Dj_frame_d.recover_test_l {A B f R S}
    (s : Dj_frame_d k κ X δ Y j) (t : Dj_frame_d k κ A δ B f)
    (fix : ∀ i, M.mem i κ → Rd_entry_d i i j) (fix' : ∀ i, M.mem i κ → Rd_entry_d i i f)
    (sq : M.IsCartesianProduct I Q κ κ) (sub : M.MemberSubset R Q)
    (rs : Rd_entry_d R S j) (seen : ∃ x, Rd_entry_d x S f) : Rd_entry_d R S f := by
  obtain_dep ⟨x,xs⟩ := seen
  have dom := (t.test_domain_l Z xs).mpr ((s.test_domain_l Z rs).mp fun p pr => (sq p).mp (sub p pr))
  have same i a (ik : M.mem i κ) (ak : M.mem a κ) : Rd_entry_d i a R ↔ Rd_entry_d i a x :=
    (s.test_read_l Z rs (fix i ik) (fix a ak)).trans
      (t.test_read_l Z xs (fix' i ik) (fix' a ak)).symm
  have eq : R = x := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pr
      obtain_dep ⟨i,ik,a,ak,tag⟩ := (sq p).mp (sub p pr)
      obtain_dep ⟨q,tag',qx⟩ := (same i a ik ak).mp ⟨p,tag,pr⟩
      exact kpair_unique_l M Z.1 tag' tag ▸ qx
    · intro px
      obtain_dep ⟨i,ik,a,ak,tag⟩ := dom p px
      obtain_dep ⟨q,tag',qr⟩ := (same i a ik ak).mpr ⟨p,tag,px⟩
      exact kpair_unique_l M Z.1 tag' tag ▸ qr
  exact eq.symm ▸ xs

/-- 对检验关系实施矩形截断，两端用同一 Δ₀ 公式。 -/
theoremₛ Dj_frame_d.bounded_test_l {g η f ξ}
    (s : Dj_frame_d k κ X δ Y j) (sq : M.IsCartesianProduct I Q κ κ)
    (yd : M.mem η δ) (xd : M.mem ξ δ) (drop : Dj_term_lt_d κ j g η f ξ) :
    ∃ R S, M.mem R X ∧ M.MemberSubset R Q ∧ Rd_entry_d R S j ∧ Rd_entry_d η ξ S ∧
      ∀ i, M.mem i κ → ∀ t, M.mem t κ → Rd_entry_d i t R →
        ∃ x y, Rd_entry_d i x g ∧ Rd_entry_d t y f ∧ M.mem x y := by
  obtain_dep ⟨U,V,uv,hit,all⟩ := drop
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have read a p : φ.denote (ρ a) p ↔ ∃ i, M.mem i a ∧ ∃ t, M.mem t a ∧ KPair_d M p i t := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨R,S,rs,low,high⟩ := s.separate_l Z uv φ (ρ κ) (ρ δ) (fun _ => s.move)
  obtain_dep ⟨p,tag,pv⟩ := hit
  refine ⟨R,S,s.inject.1.input_mem_of_pairMember rs,
    fun t tr => (sq t).mpr ((read κ t).mp ((low t).mp tr).2),rs,
    ⟨p,tag,(high p).mpr ⟨pv,(read δ p).mpr ⟨η,yd,ξ,xd,tag⟩⟩⟩,?_⟩
  rintro i ik t tk ⟨v,pair,vr⟩
  exact all i ik t tk ⟨v,pair,((low v).mp vr).1⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (s : Dj_frame_d k κ X δ Y j)
  (sq : M.IsCartesianProduct I Q κ κ)
include hw s sq

/-- 一个坏列只使用一个内部集合函数给出的检验关系表。任何局部图
能在同种子上重现这些命中，就有同一 α、同一代表列和坐标列的下降。 -/
theoremₛ Dj_long_chain_d.tests_l (ch : Dj_long_chain_d k ω κ j δ α F T) :
    ∃ H, Fn0_d ω X H ∧ (∀ n R, Rd_entry_d n R H → M.MemberSubset R Q) ∧
      ∀ j₀, (∀ n R, Rd_entry_d n R H → ∀ S, Rd_entry_d R S j →
        ∀ η ξ, M.mem η δ → M.mem ξ δ → Rd_entry_d η ξ S →
          ∃ S₀, Rd_entry_d R S₀ j₀ ∧ Rd_entry_d η ξ S₀) →
      Dj_long_chain_d k ω κ j₀ δ α F T := by
  obtain_dep ⟨tn,⟨L,fn⟩,rows,step⟩ := ch
  let φ : BinarySchema 5 :=
    ⟨closedₛ dj_drop_matrix_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [κ,j,F,T,Q].get i,fun _ => F⟩
  have read n R : φ.denote ρ n R ↔ Dj_drop_matrix_d κ j F T Q n R := readₛ dj_drop_matrix_sat_l Z.1 ..
  obtain_dep ⟨H,hf,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := X) (by
    intro n nw
    obtain_dep ⟨m,mn,mw⟩ := hw.1.2 n nw
    obtain_dep ⟨f,_,nf⟩ := fn.2.1 n nw
    obtain_dep ⟨g,_,mg⟩ := fn.2.1 m mw
    obtain_dep ⟨ξ,xd,nx⟩ := tn.2.1 n nw
    obtain_dep ⟨η,yd,my⟩ := tn.2.1 m mw
    obtain_dep ⟨R,S,rx,rq,rs,hit,less⟩ := s.bounded_test_l Z sq yd xd (step n m f g ξ η mn nf mg nx my)
    exact ⟨R,rx,(read n R).mpr ⟨rq,m,f,g,ξ,η,S,mn,nf,mg,nx,my,rs,hit,less⟩⟩)
  have choose n R (nr : Rd_entry_d n R H) := (read n R).mp (pick n R nr)
  refine ⟨H,fn0_of_function_l k hf,fun n R nr => (choose n R nr).1,?_⟩
  intro j₀ rep
  refine ⟨tn,⟨L,fn⟩,rows,?_⟩
  intro n m f g ξ η mn nf mg nx my
  obtain_dep ⟨R,_,nr⟩ := hf.2.2 n (fn.bound_l nf).1
  obtain_dep ⟨_,m',f',g',ξ',η',S,mm,nf',mg',nx',my',rs,yx,less⟩ := choose n R nr
  have eqm : m' = m := mm.eq Z.1 mn
  subst m'
  obtain rfl := (fn0_function_l k fn).1.2 n f f' nf nf'
  obtain rfl := (fn0_function_l k fn).1.2 m g g' mg mg'
  have eqx := (fn0_function_l k tn).1.2 n ξ ξ' nx nx'
  have eqy := (fn0_function_l k tn).1.2 m η η' my my'
  subst ξ' η'
  obtain_dep ⟨S₀,rs₀,hit⟩ := rep n R nr S rs η ξ (tn.bound_l my).2 (tn.bound_l nx).2 yx
  exact ⟨R,S₀,rs₀,hit,less⟩

/-- 局部图只须保留原图对所选有界检验的正命中。 -/
theoremₛ Dj_frame_d.transfer_tests_wf_l (ck : Dj_core_d k ω κ)
    (loc : ∀ H, Fn0_d ω X H → (∀ n R, Rd_entry_d n R H → M.MemberSubset R Q) →
      ∃ j₀, Dj_long_wf_d k ω κ j₀ δ ∧
        ∀ n R, Rd_entry_d n R H → ∀ S, Rd_entry_d R S j →
          ∀ η ξ, M.mem η δ → M.mem ξ δ → Rd_entry_d η ξ S →
            ∃ S₀, Rd_entry_d R S₀ j₀ ∧ Rd_entry_d η ξ S₀) :
    Dj_long_wf_d k ω κ j δ := by
  apply (dj_long_wf_iff_l C hw ck).mpr
  rintro α oa ⟨F,T,ch⟩
  obtain_dep ⟨H,fn,cut,go⟩ := ch.tests_l C hw s sq
  obtain_dep ⟨j₀,wf,rep⟩ := loc H fn cut
  exact wf.no_chain_l C hw ck oa (go j₀ rep)

/-- 实际尾段图未必是壳图的子图；只须同一列关系在两张图中逐项同像。 -/
theoremₛ Dj_frame_d.same_tests_wf_l (ck : Dj_core_d k ω κ)
    (loc : ∀ H, Fn0_d ω X H → (∀ n R, Rd_entry_d n R H → M.MemberSubset R Q) →
      ∃ j₀, Dj_long_wf_d k ω κ j₀ δ ∧
        ∀ n R, Rd_entry_d n R H → ∀ S, Rd_entry_d R S j → Rd_entry_d R S j₀) :
    Dj_long_wf_d k ω κ j δ := by
  apply s.transfer_tests_wf_l C hw sq ck
  intro H fn cut
  obtain_dep ⟨j₀,wf,eq⟩ := loc H fn cut
  exact ⟨j₀,wf,fun n R nr S rs _ _ _ _ yx => ⟨S,eq n R nr S rs,yx⟩⟩

end YesMetaZFC.SetTheory.InnerModel
