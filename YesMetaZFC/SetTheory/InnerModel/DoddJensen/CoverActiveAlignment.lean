import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveBucket

/-! # 首个未收集层在任意同步比较中的位置

两个鼠只需在共同临界点以下的指定幂集上相同；右鼠内部没有收齐该幂集
的集合。比较绝不能越过右鼠。相等或严格，精确由左鼠是否收集决定。
-/


namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t Z₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Dj_initial_d.equal_or_member_l (h : Dj_initial_d X U Y V)
    (vy : M.MemberSubset V Y) : (X = Y ∧ U = V) ∨ M.mem X Y := by
  obtain_dep ⟨a,b,oa,ob,ab,lx,ly,cut⟩ := h
  rcases KP.ordinal_trichotomy_l k oa ob with eq | lt | gt
  · subst b
    obtain rfl := ja_value_unique_l K lx ly
    exact .inl ⟨rfl,ra_cut_unique_l Z.1 cut
      ⟨fun x xv => ⟨vy x xv,xv⟩,fun _ _ h => h⟩⟩
  · exact .inr (ja_value_mem_l K lt lx ly)
  · exact (KP.mem_irrefl_d k b (ab b gt)).elim

private theoremₛ dj_source_index_l (f : Dj_leg_d k D X U E Y V j) : M.IsOrdinal D := by
  obtain_dep ⟨_,_,_,_,_,_,o,_,c',R',_,_,hist,_,so,_,_⟩ := f
  exact (((dj_history0_iff_l k).mp hist).stages o D X U c' R' so).1.ordinal

theoremₛ Dj_iterate_d.bucket_compare_l {a b i l D' E'} (hw : M.IsOmega ω)
    (p : Dj_iterate_d k D X U i a T W)
    (q : Dj_iterate_d k E Y V l b D' E')
    (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (kd : M.mem κ D) (ke : M.mem κ E)
    (pow : ∀ x, M.MemberSubset x κ → (M.mem x X ↔ M.mem x Y))
    (least : ¬ Dj_collected_d Y κ)
    (compare : Dj_initial_d T W D' E' ∨ Dj_initial_d D' E' T W) :
    (T = D' ∧ W = E' ∧ ¬ Dj_collected_d X κ) ∨
      (Dj_initial_d D' E' T W ∧ M.mem D' T ∧ Dj_collected_d X κ) := by
  obtain_dep ⟨_,f⟩ := p.leg_l Z
  obtain_dep ⟨_,g⟩ := q.leg_l Z
  have od := dj_source_index_l Z f
  have oe := dj_source_index_l Z g
  have eq x (sub : M.MemberSubset x κ) : M.mem x T ↔ M.mem x D' :=
    (p.subsets_l Z (fun y h => od.transitive κ kd y (sub y h))).symm.trans
      ((pow x sub).trans (q.subsets_l Z (fun y h => oe.transitive κ ke y (sub y h))))
  have no := fun h => least ((q.collected_l Z hw vy ke).mpr h)
  have same (tt : T = D') (_ww : W = E') : ¬ Dj_collected_d X κ :=
    fun h => no (tt ▸ (p.collected_l Z hw ux kd).mp h)
  rcases compare with left | right
  · rcases left.equal_or_member_l Z (g.base_l Z vy).2.1 with h | lt
    · exact .inl ⟨h.1,h.2,same h.1 h.2⟩
    · exact (no ⟨T,lt,fun x h sub => (eq x sub).mpr h⟩).elim
  · rcases right.equal_or_member_l Z (f.base_l Z ux).2.1 with h | lt
    · exact .inl ⟨h.1.symm,h.2.symm,same h.1.symm h.2.symm⟩
    · exact .inr ⟨right,lt,(p.collected_l Z hw ux kd).mpr
        ⟨D',lt,fun x h sub => (eq x sub).mp h⟩⟩


end YesMetaZFC.SetTheory.InnerModel
