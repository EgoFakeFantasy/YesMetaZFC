import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCode

/-! # 首缺口前驱上的完整编号与最高像

只要求每个 β<η 各有一张 β 到 κ 的单射，既不假设统一的编号集，也不把
外部小性当作层内小性。若这些单射都在首漏前驱，则 m(η)=τ、m(L)=N，
并且 τ 为 K 内的 δ 后继。若没有这些单射，给出的障碍是层内的。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η R S L N B j A a X Y T m U f : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

private theoremₛ dj_injection_bound_l {b} (oe : M.IsOrdinal η) (be : M.mem b η)
    (ke : M.mem κ η) (inj : M.IsSetInjectionFromTo I f b κ) :
    ∃ z, M.mem z η ∧ Ra_bounded_d z f := by
  have up : ∃ z, M.mem z η ∧ M.MemberSubset b z ∧ M.MemberSubset κ z := by
    rcases KP.ordinal_trichotomy_l k (oe.mem be) (oe.mem ke) with eq | lt | gt
    · exact ⟨κ,ke,eq ▸ (fun _ h => h),fun _ h => h⟩
    · exact ⟨κ,ke,(oe.mem ke).transitive b lt,fun _ h => h⟩
    · exact ⟨b,be,fun _ h => h,(oe.mem be).transitive κ gt⟩
  obtain_dep ⟨z,ze,bz,kz⟩ := up
  obtainₛ Q,sq := ⟪z ×ₖ z⟫
  refine ⟨z,ze,(ra_bounded_iff_l sq).mpr (.inr (fun p pf => ?_))⟩
  obtain_dep ⟨x,xb,y,yk,tag⟩ := (fn0_of_function_l k inj.1).1 p pf
  exact (sq p).mpr ⟨x,bz x xb,y,kz y yk,tag⟩

private set_predicate Dj_ceiling_d / dj_ceiling_m (η κ L) in M using Z.1 :=
  ⟪∀ b ∈ η, ∃ f ∈ L, co_inj0_sat_l(b,κ,f)⟫

private theoremₛ dj_ceiling_read_l (η κ L : M.Domain) :
    Formula.satisfies (⟨Fin.cases η (Fin.cases κ (fun _ => L)), fun _ => η⟩ : Env M 3)
      (dj_ceiling_m (.bound 0) (.bound 1) (.bound 2)) ↔
      ∀ b, M.mem b η → ∃ f, M.mem f L ∧ M.IsSetInjectionFromTo I f b κ := by
  rw [dj_ceiling_sat_l Z]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ => co_inj0_iff_l k

variable {t : D.Domain} (ct : D.IsCardinal J t)
  (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (gap : Ra_first_gap_d R η L a X Y) (ll : Ja_value_d R η L)
  (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N)
  (s : Dj_bounded_map_d X T m)
  (agree : ∀ x y, M.mem x X → Ra_bounded_d κ x → Rd_entry_d x y j → Rd_entry_d x y m)
  (inf : M.IsInfiniteCardinal I ω μ) (bad : Dj_failure_d k ω μ t.val U)
  (cover : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
  (num : ∀ b, M.mem b η → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f b κ)
  {d : D.Domain} (dd : d.val = δ)
include hw ct g gap ll ln cn s agree inf bad cover num dd

/-- 在 κ 编号有穷尽性时，η 以下的整个壳序数图进入常值图。
最低反例的共尾性同时将 τ 挤到 K 的 δ 后继。 -/
theoremₛ Dj_lift_d.numbered_top_l :
    (∀ b c, M.mem b η → Rd_entry_d b c j → Rd_entry_d b c m) ∧
    D.IsHartogsNumber J t d ∧
    ∀ ν, Rd_entry_d η ν m → M.MemberSubset t.val ν := by
  subst δ
  have map (b) (be : M.mem b η) :
      ∃ c, Rd_entry_d b c j ∧ Rd_entry_d b c m ∧ Dj_small_d k ω d.val c := by
    obtain_dep ⟨f,fx,num'⟩ := num b be
    have bx := ja_value_mono_l K gap.above ll gap.level b (ja_value_ordinals_l K g.height ll b be)
    obtain_dep ⟨c,bc,bm,sm,_⟩ := g.numbered_image_l Z hw ct gap ln cn s agree
      (g.height.mem be).transitive bx fx num'
    exact ⟨c,bc,bm,sm⟩
  have above (x) (xt : M.mem x t.val) :
      ∃ b c, M.mem b η ∧ Rd_entry_d b c m ∧ M.mem x c ∧ M.mem c t.val ∧ Dj_small_d k ω d.val c := by
    obtain_dep ⟨y,yu,xy⟩ := ((bad.cofinal_l Z hw inf).2.2 x).mp xt
    obtain_dep ⟨b,by'⟩ := cover y yu
    have be := (g.toLr_map_d.mem_l Z hw by' g.image).mpr (bad.sub y yu)
    obtain_dep ⟨c,bc,bm,sm⟩ := map b be
    obtain rfl := g.toLr_map_d.unique_l by' bc
    exact ⟨b,_,be,bm,xy,bad.sub _ yu,sm⟩
  refine ⟨?_,⟨ct.1,?_⟩,?_⟩
  · intro b c be bc
    obtain_dep ⟨_,bx,bm,_⟩ := map b be
    exact g.toLr_map_d.unique_l bx bc ▸ bm
  · intro x ox
    constructor
    · intro xt
      obtain_dep ⟨_,c,_,_,xc,ct',sm⟩ := above x.val xt
      let y : D.Domain := ⟨c,sm.1⟩
      obtain_dep ⟨i,ix⟩ := ZF.exists_inclusionInjection W J
        (show D.MemberSubset x y from (ct.1.mem (show D.mem y t from ct')).transitive x xc)
      obtain_dep ⟨f,fy⟩ := dj_small_core_l Z hw (a := y) (d := d) sm
      exact ZF.exists_compositionInjection W J ix fy
    · intro small
      obtain_dep ⟨_,_,_,_,_,dt,_⟩ := g.slice
      rcases KP.ordinal_trichotomy_l l ox ct.1 with eq | lt | gt
      · exact (ZF.cardinal_not_le_member_l J W ct (μ := d) dt (eq ▸ small)).elim
      · exact lt
      · obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection W J (ox.transitive t gt)
        obtain_dep ⟨_,inj⟩ := small
        exact (ZF.cardinal_not_le_member_l J W ct (μ := d) dt
          (ZF.exists_compositionInjection W J inc inj)).elim
  · intro ν en x xt
    obtain_dep ⟨_,c,be,bm,xc,_⟩ := above x xt
    exact (s.ordinal_l Z en g.height).transitive c ((s.member_l bm en).mp be) x xc

/-- 最高像没有多余部分。目标谓词只须在 K 中，并不要求它等于原谓词。 -/
theoremₛ Dj_lift_d.numbered_ceiling_l (ea : M.mem η a) (fr : Dj_frame_d k κ X δ T m)
    (rs : Rd_entry_d R S m) (cs : Dj_core_d k ω S) (nn : Ja_value_d S t.val N) :
    D.IsHartogsNumber J t d ∧ Rd_entry_d η t.val m ∧ Rd_entry_d L N m ∧ M.mem N T ∧
      ∀ b c, M.mem b η → Rd_entry_d b c j → Rd_entry_d b c m := by
  obtain ⟨rows,next,top⟩ := g.numbered_top_l Z hw ct gap ll ln cn s agree inf bad cover num dd
  obtain_dep ⟨ν,V,en,lv,_,on',val,vt⟩ :=
    s.predicate_level_l Z fr rs gap.ordinal gap.level ea g.above ll
  have cv := cs.jensen_l Z hw on' val
  have small (b) (be : M.mem b η) : ∃ f, M.mem f L ∧ M.IsSetInjectionFromTo I f b κ := by
    obtain_dep ⟨f,fx,inj⟩ := num b be
    obtain_dep ⟨u,ue,low⟩ := dj_injection_bound_l Z g.height be g.above inj
    exact ⟨f,gap.old ue fx low,inj⟩
  let ρ (b c D' : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases c (fun _ => D')),fun _ => b⟩
  let φ := dj_ceiling_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have eq := s.delta (φ := φ) (.forallMem _ (.existsMem _ (co_inj0_delta_l ..)))
    (by simp -implicitDefEqProofs [φ]) (ρ η κ L) (ρ ν δ V)
    (Fin.cases en (Fin.cases fr.move (fun _ => lv)))
  have up := (dj_ceiling_read_l Z ν δ V).mp (eq.mp ((dj_ceiling_read_l Z η κ L).mpr small))
  have same : ν = t.val := by
    rcases KP.ordinal_trichotomy_l k on' bad.ordinal with e | lt | gt
    · exact e
    · exact (KP.mem_irrefl_d k ν (top ν en ν lt)).elim
    · obtain_dep ⟨f,fv,inj⟩ := up t.val gt
      have sm : Dj_small_d k ω d.val t.val := ⟨t.property,f,cv.transitive_l Z fv,dd.symm ▸ inj⟩
      exact (KP.mem_irrefl_d l t ((next.2 t ct.1).mpr (dj_small_core_l Z hw sm))).elim
  have sameV := ja_value_unique_l K (same ▸ val) nn
  exact ⟨next,same ▸ en,sameV ▸ lv,sameV ▸ vt,rows⟩

end YesMetaZFC.SetTheory.InnerModel
