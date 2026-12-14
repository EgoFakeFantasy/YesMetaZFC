import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCoding
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderProjection

/-! # 最小编号的坐标投影

目标内的最小编号可由有界公式拉回源层；编号和被编号序数均可按坐标变化。
若在某序数上首次有一列坐标不能由单个公共坐标投影，该序数必是背景中
可数共尾的 K 基数。此障碍与下降代表的最小值域界不同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X δ Y j v H T η R : M.Domain}

section
variable (a : Extensional M)
private set_predicate Dj_best_d / dj_best_m (κ H x f) in M using a :=
  ⟪∀ c ∈ κ, ∀ h ∈ H, co_inj0_sat_l(x,c,h) → co_inj0_sat_l(x,c,f)⟫

private set_predicate Dj_best_list_d / dj_best_list_m (κ H F) in M using a :=
  ⟪∀ x ∈ κ, ∃ f ∈ H, rd_entry0_sat_l(x,f,F) ∧ Dj_best_d(κ,H,x,f)⟫

private set_predicate Dj_best_back_d / dj_best_back_m (κ i H F y x) in M using a :=
  ⟪∀ f ∈ H, rd_entry0_sat_l(x,f,F) → ∀ c ∈ κ, co_inj0_sat_l(x,c,f) →
    ∀ z ∈ x, rd_entry0_sat_l(z,i,f) → Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

private set_predicate Dj_best_pull_d / dj_best_pull_m (κ H F p q y t) in M using a :=
  ⟪∀ x ∈ κ, rd_entry0_sat_l(t,x,p) → ∀ i ∈ κ, rd_entry0_sat_l(t,i,q) → Dj_best_back_d(κ,i,H,F,y,x)⟫

private set_predicate Dj_best_pull_all_d / dj_best_pull_all_m (κ H F p q r) in M using a :=
  ⟪∀ t ∈ κ, ∀ y ∈ κ, rd_entry0_sat_l(t,y,r) → Dj_best_pull_d(κ,H,F,p,q,y,t)⟫
end

private theoremₛ dj_best_delta_l {n} (κ H x f : Term n) :
    (dj_best_m κ H x f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (co_inj0_delta_l ..) (co_inj0_delta_l ..)))

private theoremₛ dj_best_list_delta_l {n} (κ H F : Term n) :
    (dj_best_list_m κ H F).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (dj_best_delta_l ..)))

private theoremₛ dj_best_back_delta_l {n} (κ i H F y x : Term n) :
    (dj_best_back_m κ i H F y x).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (co_inj0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))))

private theoremₛ dj_best_pull_delta_l {n} (κ H F p q y t : Term n) :
    (dj_best_pull_m κ H F p q y t).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (dj_best_back_delta_l ..))))

private theoremₛ dj_best_pull_all_delta_l {n} (κ H F p q r : Term n) :
    (dj_best_pull_all_m κ H F p q r).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (dj_best_pull_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ dj_best_exists_l (ok : M.IsOrdinal κ) (ne : ∃ u, M.mem u H) (x : M.Domain) :
    ∃ f, M.mem f H ∧ Dj_best_d κ H x f := by
  let φ : UnarySchema 2 := ⟨closedₛ Formula.existsMem (.bound 2) (co_inj0_m (.bound 2) (.bound 1) .newest)⟩
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => H),fun _ => x⟩
  have sat c : φ.denote ρ c ↔ ∃ f, M.mem f H ∧ Co_inj0_d x c f := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, co_inj0_sat_l Z.1]
    rfl
  by_cases yes : ∃ c, M.mem c κ ∧ φ.denote ρ c
  · obtain_dep ⟨c,ck,src⟩ := yes
    obtain_dep ⟨b,ob,hit,least⟩ := ZF.ordinal_min_l Z φ ρ (ok.mem ck) src
    obtain_dep ⟨f,fh,fi⟩ := (sat b).mp hit
    refine ⟨f,fh,?_⟩
    intro t tk e eh ei
    have bt : M.MemberSubset b t := by
      rcases KP.ordinal_trichotomy_l k ob (ok.mem tk) with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact (ok.mem tk).transitive b lt
      · exact (least t gt ((sat t).mpr ⟨e,eh,ei⟩)).elim
    have inj := (co_inj0_iff_l k).mp fi
    exact (co_inj0_iff_l k).mpr ⟨fn0_function_l k ((fn0_of_function_l k inj.1).mono_target_l bt),inj.2⟩
  obtain_dep ⟨f,fh⟩ := ne
  exact ⟨f,fh,fun c ck h hh hi => (yes ⟨c,ck,(sat c).mpr ⟨h,hh,hi⟩⟩).elim⟩

variable (s : Dj_frame_d k κ X δ Y j) (ht : Rd_entry_d H T j)
include s ht

private theoremₛ Dj_frame_d.best_table_l (oe : M.IsOrdinal η) (lev : Ja_value_d R η X)
    (ok : M.IsOrdinal κ) (ne : ∃ f, M.mem f T) :
    ∃ F G, Fn0_d κ H F ∧ Rd_entry_d F G j ∧ Dj_best_list_d δ T G := by
  have fn := s.inject.1
  let χ : Formula 1 1 := Formula.existsMem .newest (Formula.extensionalEq .newest .newest)
  let ε (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have read a : Formula.satisfies (ε a) χ ↔ ∃ f, M.mem f a := by
    simp only [χ,Formula.satisfies_existsMem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,
      and_true,eq_self]
    rfl
  have ex := (read H).mp ((s.delta (p := χ) (.existsMem _ (.atom ..))
    (by simp -implicitDefEqProofs [χ]) (ε H) (ε T) (fun _ => ht)).mpr ((read T).mpr ne))
  let ψ : Delta0BinarySchema 2 := {
    code := closedₛ dj_best_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ dj_best_delta_l .. }
  let τ : Env M 2 := ⟨Fin.cases κ (fun _ => H),fun _ => κ⟩
  have check x f : ψ.denote τ f x ↔ Dj_best_d κ H x f := readₛ dj_best_sat_l Z.1 ..
  have kl := fn.input_mem_of_pairMember s.move
  have hl := fn.input_mem_of_pairMember ht
  obtain_dep ⟨F,fl,ff,choose⟩ := ja_uniform_l Z oe lev kl hl ψ τ (Fin.cases kl (fun _ => hl)) (by
    intro x _
    obtain_dep ⟨f,fh,pick⟩ := dj_best_exists_l Z ok ex x
    exact ⟨f,fh,(check x f).mpr pick⟩)
  have table : Dj_best_list_d κ H F := by
    intro x xk
    obtain_dep ⟨f,fh,xf⟩ := ff.2.1 x xk
    exact ⟨f,fh,xf,(check x f).mp (choose x f xf)⟩
  obtain_dep ⟨G,_,fg⟩ := fn.2.2 F fl
  let φ : Formula 1 3 := dj_best_list_m (.bound 0) (.bound 1) (.bound 2)
  let σ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have get a b c : Formula.satisfies (σ a b c) φ ↔ Dj_best_list_d a b c := dj_best_list_sat_l Z.1 ..
  have out := s.delta (p := φ) (dj_best_list_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (σ κ H F) (σ δ T G) (Fin.cases s.move (Fin.cases ht (fun _ => fg)))
  exact ⟨F,G,ff,fg,(get δ T G).mp (out.mp ((get κ H F).mpr table))⟩

/-- 在目标中选实际的最小编号。凡一个共同坐标投影出 ξ 及号码 i，
它就可投影出被编号为 i 的序数。此处不要求 κ、目标界或 i 在固定范围内。 -/
theoremₛ Dj_frame_d.project_number_l (oe : M.IsOrdinal η) (lev : Ja_value_d R η X)
    (ok : M.IsOrdinal κ) {ξ b₀ : M.Domain} (ld : M.mem b₀ δ)
    (number : ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f ξ b₀)
    (xd : M.mem ξ δ) :
    ∃ h, M.mem h T ∧ M.IsSetInjectionFromTo I h ξ b₀ ∧
      ∀ ⦃ζ i u p q⦄, Rd_entry_d ζ i h → M.mem u δ →
        Dj_proj_d κ j u ξ p → Dj_proj_d κ j u i q → ∃ r, Dj_proj_d κ j u ζ r := by
  obtain_dep ⟨f,ft,fi⟩ := number
  obtain_dep ⟨F,G,ff,fg,dst⟩ := s.best_table_l Z ht oe lev ok ⟨f,ft⟩
  obtain_dep ⟨h,ht',xh,best⟩ := dst ξ xd
  have inj := best b₀ ld f ft ((co_inj0_iff_l k).mpr fi)
  have hi := (co_inj0_iff_l k).mp inj
  refine ⟨h,ht',hi,?_⟩
  rintro ζ i u p q zi ud ⟨fp,P,pp,ux⟩ ⟨fq,Q,qq,ui⟩
  have zx := hi.1.input_mem_of_pairMember zi
  have id' := (s.function_l Z qq fq).bound_l ui
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ dj_best_pull_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ dj_best_pull_delta_l .. }
  let ρ : Env M 5 := ⟨Fin.cases κ (Fin.cases H (Fin.cases F (Fin.cases p (fun _ => q)))),fun _ => κ⟩
  have sat t y : φ.denote ρ y t ↔ Dj_best_pull_d κ H F p q y t := readₛ dj_best_pull_sat_l Z.1 ..
  have pick t (tk : M.mem t κ) : ∃ y, M.mem y κ ∧ φ.denote ρ y t := by
    obtain_dep ⟨x,xk,tx⟩ := fp.2.1 t tk
    obtain_dep ⟨n,_,tn⟩ := fq.2.1 t tk
    obtain_dep ⟨f,_,xf⟩ := ff.2.1 x xk
    have with' y (back : Dj_best_back_d κ n H F y x) : φ.denote ρ y t := by
      refine (sat t y).mpr ?_
      intro x' _ tx' n' _ tn'
      obtain rfl := (fn0_function_l k fp).1.2 t x x' tx tx'
      obtain rfl := (fn0_function_l k fq).1.2 t n n' tn tn'
      exact back
    by_cases hit : ∃ z, M.mem z x ∧ Rd_entry_d z n f
    · obtain_dep ⟨z,zx',zi'⟩ := hit
      refine ⟨z,ok.transitive x xk z zx',with' z ?_⟩
      intro e _ xe c _ fi w _ wi
      obtain rfl := (fn0_function_l k ff).1.2 x f e xf xe
      exact ((co_inj0_iff_l k).mp fi).2 w z n wi zi'
    refine ⟨x,xk,with' x ?_⟩
    intro e _ xe c _ _ w wx wi
    obtain rfl := (fn0_function_l k ff).1.2 x f e xf xe
    exact (hit ⟨w,wx,wi⟩).elim
  have fn := s.inject.1
  obtain_dep ⟨r,rx,fr,sel⟩ := s.select φ ρ (Fin.cases (fn.input_mem_of_pairMember s.move)
    (Fin.cases (fn.input_mem_of_pairMember ht) (Fin.cases (fn.input_mem_of_pairMember fg)
      (Fin.cases (fn.input_mem_of_pairMember pp) (fun _ => fn.input_mem_of_pairMember qq))))) pick
  obtain_dep ⟨U,_,rr⟩ := fn.2.2 r rx
  let ψ : Formula 1 6 := dj_best_pull_all_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  let τ (a b c d e f : M.Domain) : Env M 6 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (fun _ => f))))),fun _ => a⟩
  have read a b c d e f : Formula.satisfies (τ a b c d e f) ψ ↔ Dj_best_pull_all_d a b c d e f :=
    dj_best_pull_all_sat_l Z.1 ..
  have test := s.delta (p := ψ) (dj_best_pull_all_delta_l ..)
    (by simp -implicitDefEqProofs [ψ])
    (τ κ H F p q r) (τ δ T G P Q U) (Fin.cases s.move (Fin.cases ht (Fin.cases fg
      (Fin.cases pp (Fin.cases qq (fun _ => rr))))))
  have rule : Dj_best_pull_all_d κ H F p q r := fun t _ y _ ty => (sat t y).mp (sel t y ty)
  have out := (read δ T G P Q U).mp (test.mp ((read κ H F p q r).mpr rule))
  obtain_dep ⟨y,yd,uy⟩ := (s.function_l Z rr fr).2.1 u ud
  exact ⟨r,fr,U,rr,(out u ud y yd uy ξ xd ux i id'.2 ui h ht' xh b₀ ld inj ζ zx zi).symm ▸ uy⟩

omit ht in
/-- 已固定的临界点以下坐标可从任意一点投影，不要求齐全的幂集。 -/
theoremₛ Dj_frame_d.project_fixed_l {u i} (ud : M.mem u δ) (ik : M.mem i κ) (ii : Rd_entry_d i i j) :
    ∃ q, Dj_proj_d κ j u i q := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ Formula.extensionalEq (.bound 1) (.bound 2)
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 1 := ⟨fun _ => i,fun _ => i⟩
  have read x y : φ.denote ρ y x ↔ y = i := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨q,qx,fq,sel⟩ := s.select φ ρ (fun _ => s.inject.1.input_mem_of_pairMember ii)
    (fun x _ => ⟨i,ik,(read x i).mpr rfl⟩)
  obtain_dep ⟨Q,_,qq⟩ := s.inject.1.2.2 q qx
  let ψ : Formula 1 3 := Formula.forallMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3))
  let τ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have sat a b c : Formula.satisfies (τ a b c) ψ ↔ ∀ t, M.mem t a → Rd_entry_d t b c := by
    simp only [ψ, Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have out := s.delta (p := ψ) (.forallMem _ (rd_entry0_delta_l ..))
    (by simp -implicitDefEqProofs [ψ]) (τ κ i q) (τ δ i Q)
    (Fin.cases s.move (Fin.cases ii (fun _ => qq)))
  refine ⟨q,fq,Q,qq,(sat δ i Q).mp (out.mp ((sat κ i q).mpr ?_)) u ud⟩
  intro t tk
  obtain_dep ⟨y,_,ty⟩ := fq.2.1 t tk
  exact (read t y).mp (sel t y ty) ▸ ty

/-- 当编号取值于临界点以下时，单一坐标即已足够。 -/
theoremₛ Dj_frame_d.project_card_l (oe : M.IsOrdinal η) (lev : Ja_value_d R η X)
    (ok : M.IsOrdinal κ) (kd : M.mem κ δ)
    (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    {ξ ζ} (number : ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f ξ κ)
    (xd : M.mem ξ δ) (zx : M.mem ζ ξ) : ∃ p, Dj_proj_d κ j ξ ζ p := by
  obtain_dep ⟨h,_,inj,read⟩ := s.project_number_l Z ht oe lev ok kd number xd
  obtain_dep ⟨i,iv,zi⟩ := inj.1.2.2 ζ zx
  obtain_dep ⟨p,pr,_⟩ := s.identity_l Z xd
  obtain_dep ⟨q,qr⟩ := s.project_fixed_l Z xd iv (fix i iv)
  exact read zi xd pr qr

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X δ θ Y j H T η R : M.Domain}

section
variable (a : Extensional M)

/-- 整列用单个坐标编码；只量化模型内部的表、坐标及函数。 -/
set_predicate Dj_joint_row_d / dj_joint_row_m (κ δ j F) in M using a :=
  ⟪∃ u ∈ δ, ∀ n z, rd_entry0_sat_l(n,z,F) → ∃ p, Fn0_d(κ,κ,p) ∧
    ∃ P, rd_entry0_sat_l(p,P,j) ∧ rd_entry0_sat_l(u,z,P)⟫

private set_predicate Dj_lost_row_d / dj_lost_row_m (ω κ δ j θ) in M using a :=
  ⟪∃ F, Fn0_d(ω,θ,F) ∧ ¬ Dj_joint_row_d(κ,δ,j,F)⟫
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

variable (s : Dj_frame_d k κ X δ Y j) (ht : Rd_entry_d H T j)
  (oe : M.IsOrdinal η) (lev : Ja_value_d R η X) (lim : M.IsLimitOrdinal κ)
  (kd : M.mem κ δ) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
include s ht oe lev lim kd fix hw

/-- 若 θ<δ 以下有一列坐标不能同时投影，则首次出现这种列的高度是
κ 以上、在背景中可数共尾的 K 基数。注意这是坐标门槛，不把它当作
最小下降值域，也不声称所有无法合并的列都产生下降。 -/
theoremₛ Dj_frame_d.first_lost_row_l (od : M.IsOrdinal δ)
    (num : ∀ ⦃x y : D.Domain⦄, M.mem x.val δ → M.mem y.val δ →
      D.CardinalLessOrEqual J x y → ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f x.val y.val)
    (td : M.mem θ δ) {F} (ft : Fn0_d ω θ F) (lost : ¬ Dj_joint_row_d κ δ j F) :
    ∃ b : D.Domain, M.mem κ b.val ∧ M.MemberSubset b.val θ ∧ D.IsCardinal J b ∧
      ¬ Lr_wide_d ω b.val ∧ (∃ S, Fn0_d ω b.val S ∧ ¬ Dj_joint_row_d κ δ j S) ∧
      ∀ x, M.mem x b.val → ∀ S, Fn0_d ω x S → Dj_joint_row_d κ δ j S := by
  let φ : UnarySchema 4 := ⟨closedₛ dj_lost_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,κ,δ,j].get i,fun _ => ω⟩
  have read x : φ.denote ρ x ↔ Dj_lost_row_d ω κ δ j x := readₛ dj_lost_row_sat_l Z.1 ..
  have bad := (read θ).mpr ⟨F,ft,lost⟩
  obtain_dep ⟨b,ob,loss,least⟩ := ZF.ordinal_min_l Z φ ρ (od.mem td) bad
  obtain_dep ⟨S,sb,miss⟩ := (read b).mp loss
  have min x (xb : M.mem x b) G (gx : Fn0_d ω x G) : Dj_joint_row_d κ δ j G :=
    Classical.byContradiction fun h => least x xb ((read x).mpr ⟨G,gx,h⟩)
  have bt : M.MemberSubset b θ := by
    rcases KP.ordinal_trichotomy_l k ob (od.mem td) with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (od.mem td).transitive _ lt
    · exact (least _ gt bad).elim
  have bd : M.mem b δ := by
    rcases KP.ordinal_trichotomy_l k ob (od.mem td) with eq | lt | gt
    · exact eq ▸ td
    · exact od.transitive _ td _ lt
    · exact (least _ gt bad).elim
  have over : M.mem κ b := by
    have contra (bk : M.MemberSubset b κ) : False := by
      apply miss
      refine ⟨κ,kd,?_⟩
      intro n z nz
      have zk := bk z (sb.bound_l nz).2
      exact s.project_fixed_l Z kd zk (fix z zk)
    rcases KP.ordinal_trichotomy_l k lim.1 ob with eq | lt | gt
    · exact (contra (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (contra (lim.1.transitive _ gt)).elim
  let v : D.Domain := ⟨b,dj_core_ordinal_l Z b ob⟩
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := v)).mpr ob
  refine ⟨v,over,bt,⟨ov,?_⟩,?_,⟨S,sb,miss⟩,min⟩
  · intro h hb eq
    obtain_dep ⟨e,inj,_⟩ := eq.symm W J
    have hd := od.transitive b bd h.val hb
    obtain_dep ⟨f,_,fi,read'⟩ := s.project_number_l Z ht oe lev lim.1 hd
      (num (x := v) (y := h) bd hd ⟨e,inj⟩) bd
    obtainₛ G,gf,comp := ⟪f ∘ S⟫ via (fn0_function_l k sb), fi.1
    obtain_dep ⟨u,ud,all⟩ := min h.val hb G (fn0_of_function_l k gf)
    obtain_dep ⟨p,q,px,qx,fp,fq,hit⟩ := ja_coordinates_l Z hw oe lev lim
      (s.inject.1.input_mem_of_pairMember s.move)
    obtain_dep ⟨w,a,c,wd,wa,wc⟩ := s.combine_l Z px qx fp fq hit bd ud
    apply miss
    refine ⟨w,wd,?_⟩
    intro n z nz
    obtain_dep ⟨i,_,zi⟩ := fi.1.2.2 z (sb.bound_l nz).2
    have ni := (comp n i).mpr ⟨(sb.bound_l nz).1,z,nz,zi⟩
    obtain_dep ⟨r,ui⟩ := all n i ni
    obtain_dep ⟨m,wi,_⟩ := s.comp_l Z wc (q := r) ui
    exact read' zi wd wa wi
  · intro wide
    obtain_dep ⟨x,xb,small⟩ := wide S sb
    exact miss (min _ xb S (sb.retarget_l small))

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X δ θ Y j H T η R : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
  (s : Dj_frame_d k κ X δ Y j) (cl : Dj_core_d k ω X)
include hw s cl

/-- 每列可以使用不同的单坐标；整个证明不在模型外选取代表列。 -/
theoremₛ Dj_frame_d.joint_wf_l
    (single : ∀ u, M.mem u δ → ∀ P, (∀ x, M.mem x P ↔ x = u) → Dj_long_wf_d k ω κ j P)
    (joint : ∀ F, Fn0_d ω θ F → Dj_joint_row_d κ δ j F) :
    Dj_long_wf_d k ω κ j θ := by
  have ck := cl.transitive_l Z (s.inject.1.input_mem_of_pairMember s.move)
  apply dj_long_wf_directed_l C hw ck
  intro F fn
  obtain_dep ⟨u,ud,hit⟩ := joint F fn
  obtainₛ P,one := ⟪{u}⟫
  obtainₛ U,ran := ⟪ranₛ(F)⟫ via fn0_function_l k fn
  refine ⟨U,fn.retarget_l (fun n x nx => (ran x).mpr ⟨n,nx⟩),
    s.project_wf_l C hw cl (fun x xp => ((one x).mp xp).symm ▸ ud) ?_ (single u ud P one)⟩
  intro x xu
  obtain_dep ⟨n,nx⟩ := (ran x).mp xu
  obtain_dep ⟨p,pr⟩ := hit n x nx
  exact ⟨u,p,(one u).mpr rfl,pr⟩

end YesMetaZFC.SetTheory.InnerModel
