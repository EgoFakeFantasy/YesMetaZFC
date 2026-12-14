import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameBinary

/-! # 从对象语言读名指令恢复任意给定公式

将两个高层槽打包成一个高层有序对，在低层量化其任一有效名字。
递归参数仅是待解释公式的外部槽数，不是归约次数、内部程序长度或序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ d B Q R c C P S D G A β : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lb : Ja_value_d A β B)
  (low : Spred_d I d B Q R) (al : Ra_closed_d Q B) (high : Spred_d I c C P S)
  (tc : M.TransitiveSet C) (m : Dj_machine_d k ω κ d B c C D G)
local_alias "L" => smdl_structure_l I (R := R) low.1.2.1
local_alias "N" => smdl_structure_l I (R := S) high.1.2.1
local_alias "SB" => {z // M.mem z B}
local_alias "SC" => {z // M.mem z C}


variable (cl : Rd_closed_d C)

private def dj_name_zip {X : Type u} {n : Nat} (z : X) (x : Fin (n+3) → X) :
    Fin (n+2) → X := Fin.cases z (fun i => x i.succ.succ)

include tc in
private theoremₛ dj_query_zip_l {n} {F : (Fin (n+3) → SC) → Prop} (q : Dj_query_d N F) :
    ∃ U : (Fin (n+2) → SC) → Prop, Dj_query_d N U ∧
      ∀ (y : Fin (n+3) → SC) (z : SC), KPair_d M z.val (y 0).val (y 1).val →
        (U (dj_name_zip z y) ↔ F y) := by
  let a : Fin 3 → Fin (n+4) := Fin.cases 2 (Fin.cases 0 (fun _ => 1))
  let b : Fin (n+3) → Fin (n+4) := Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))
  have cut := (dj_names_pair_l Z high tc).rename_l a
  have part := (cut.conj_l (q.rename_l b)).exists_l.exists_l
  refine ⟨_,part,fun y z zy => ?_⟩
  let arg (u v : SC) : Fin (n+4) → SC := Fin.cases u (Fin.cases v (dj_name_zip z y))
  have same : (fun i => arg (y 0) (y 1) (b i)) = y :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  change (∃ v u : SC, KPair_d M z.val u.val v.val ∧ F (fun i => arg u v (b i))) ↔ _
  constructor
  · rintro ⟨v,u,pair,test⟩
    have eq := kpair_injective_l M pair zy
    obtain rfl : y 0 = u := Subtype.ext eq.1.symm
    obtain rfl : y 1 = v := Subtype.ext eq.2.symm
    exact (Iff.of_eq (congrArg F same)).mp test
  · exact fun h => ⟨y 1,y 0,zy,(Iff.of_eq (congrArg F same)).mpr h⟩

include hw ob lb al tc m cl in
private theoremₛ dj_name_rows_l {n} {F : (Fin (n+2) → SC) → Prop} (q : Dj_query_d N F) (o : Bool) :
    ∃ T : (Fin (n+2) → SB) → Prop, Dj_query_d L T ∧
      ∀ (x : Fin (n+2) → SB) (y : Fin (n+2) → SC),
        (∀ i, M.mem (x i).val D ∧ Rd_entry_d (x i).val (y i).val G) →
        (T x ↔ Ra_fq_sign_d o (F y)) := by
  induction n with
  | zero => exact m.binary_l Z hw ob lb low al high tc q o
  | succ n ih =>
    obtain ⟨F',qF,zip⟩ := dj_query_zip_l Z high tc q
    obtain ⟨U,qU,run⟩ := ih qF
    obtain ⟨V,qV,pair⟩ := m.pair_l Z hw ob lb low al high tc
    let a : Fin 1 → Fin (n+4) := fun _ => 0
    let b : Fin 3 → Fin (n+4) := Fin.cases 0 (Fin.cases 1 (fun _ => 2))
    let c : Fin (n+2) → Fin (n+4) := Fin.cases 0 (fun i => i.succ.succ.succ)
    let head {X : Type u} (t : X) (x : Fin (n+3) → X) : Fin 3 → X :=
      Fin.cases t (Fin.cases (x 0) (fun _ => x 1))
    have ok := (m.legal_l Z hw ob lb low al).rename_l a
    have out := (ok.conj_l ((qV.rename_l b).conj_l (qU.rename_l c))).exists_l
    refine ⟨_,out,fun x y good => ?_⟩
    have test (w : SB) (z : SC) (wd : M.mem w.val D) (wz : Rd_entry_d w.val z.val G) :
        (V (head w x) ↔ KPair_d M z.val (y 0).val (y 1).val) ∧
          (U (dj_name_zip w x) ↔ Ra_fq_sign_d o (F' (dj_name_zip z y))) := by
      exact ⟨pair (head w x) (head z y) (Fin.cases ⟨wd,wz⟩ (Fin.cases (good 0) (Fin.cases (good 1) (fun j => j.elim0)))),
        run (dj_name_zip w x) (dj_name_zip z y) (Fin.cases ⟨wd,wz⟩ (fun j => good j.succ.succ))⟩
    have arg (w : SB) : (fun i => Fin.cases (motive := fun _ => SB) w x (b i)) = head w x :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    have row (w : SB) : (fun i => Fin.cases (motive := fun _ => SB) w x (c i)) =
        dj_name_zip w x := funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨w,wd,pw,uw⟩
      obtain_dep ⟨z,zc,wz⟩ := m.2.2.2.1.2.1 w.val wd
      have l := test w ⟨z,zc⟩ wd wz
      have pz := l.1.mp ((Iff.of_eq (congrArg V (arg w))).mp pw)
      exact (ra_fq_sign_congr_l o (zip y _ pz)).mp
        (l.2.mp ((Iff.of_eq (congrArg U (row w))).mp uw))
    · intro value
      obtain_dep ⟨z,zy⟩ := I.total (y 0).val (y 1).val
      have zc := cl .opair _ _ _ (y 0).property (y 1).property (y 0).property _
        (rd_opair_value_l Z.1 zy)
      obtain_dep ⟨t,td,tz⟩ := m.2.2.2.2.1 z zc
      let w : SB := ⟨t,m.2.2.1 t td⟩
      have l := test w ⟨z,zc⟩ td tz
      exact ⟨w,td,(Iff.of_eq (congrArg V (arg w))).mpr (l.1.mpr zy),
        (Iff.of_eq (congrArg U (row w))).mpr
          (l.2.mpr ((ra_fq_sign_congr_l o (zip y ⟨z,zc⟩ zy)).mpr value))⟩

include hw ob lb al tc m cl in
theoremₛ Dj_machine_d.decode_l :
    Dj_names_d k ω low high D G ∧ Dj_name_index_d k low κ D G := by
  refine ⟨⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.legal_l Z hw ob lb low al,?_⟩,
    m.index_l Z hw ob lb low al⟩
  intro n F q o
  obtain_dep ⟨z,zc⟩ := high.1.2.1
  obtain_dep ⟨w,wd,wz⟩ := m.2.2.2.2.1 z zc
  let u : SB := ⟨w,m.2.2.1 w wd⟩
  let v : SC := ⟨z,zc⟩
  have pad := q.rename_l (Fin.castAdd 2)
  obtain ⟨T,qT,run⟩ := dj_name_rows_l Z hw ob lb low al high tc m cl pad o
  let s : Fin (n+2) → Fin n ⊕ SB := Fin.addCases Sum.inl (fun _ => .inr u)
  refine ⟨_,qT.arg_l s,fun x y good => ?_⟩
  let Y := Fin.addCases (motive := fun _ : Fin (n+2) => SC) y (fun _ => v)
  refine (run _ Y ?_).trans (ra_fq_sign_congr_l o (Iff.of_eq (congrArg F ?_)))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [s,Y,Fin.addCases_left]
      exact good j
    · simp only [s,Y,Fin.addCases_right]
      exact ⟨wd,wz⟩
  · exact funext (fun i => Fin.addCases_left ..)

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y T D E F G A B C a b c U V W i j l R S N : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 两个任意有效机器的闭合性；没有关于上一段长度的元理论前提。 -/
theoremₛ Dj_machine_d.compose_l (hw : M.IsOmega ω)
    (ox : M.IsOrdinal i) (lx : Ja_value_d U i X) (low : Spred_d I a X A R) (ax : Ra_closed_d A X)
    (oy : M.IsOrdinal j) (ly : Ja_value_d V j Y) (mid : Spred_d I b Y B S) (ay : Ra_closed_d B Y)
    (ot : M.IsOrdinal l) (lt : Ja_value_d W l T) (high : Spred_d I c T C N) (at₀ : Ra_closed_d C T)
    (sy : M.MemberSubset κ Y) (st : M.MemberSubset κ T)
    (ct : Dj_core_d k ω T)
    (f : Dj_machine_d k ω κ a X b Y D F) (g : Dj_machine_d k ω κ b Y c T E G) :
    ∃ D' F', Dj_machine_d k ω κ a X c T D' F' := by
  obtain ⟨r,ri⟩ := f.decode_l Z hw ox lx low ax mid (ja_value_trans_l K ly) (ja_value_closed_l K oy ly).1
  obtain ⟨s,si⟩ := g.decode_l Z hw oy ly mid ay high (ja_value_trans_l K lt) (ja_value_closed_l K ot lt).1
  obtain_dep ⟨D',F',q,qi⟩ := r.index_compose_l Z hw ct sy st s ri si
  exact ⟨D',F',q.machine_l Z hw (ja_value_trans_l K lx) ot lt at₀ qi⟩

end YesMetaZFC.SetTheory.InnerModel
